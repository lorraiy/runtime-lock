;; Runtime-Lock: Privacy-Preserving Identity Verification
;; A temporal credential validation system using zero-knowledge commitment architecture.
;; Credentials are time-locked, anonymized, and tied to on-chain reputation scores.

;; =============================================================================
;; CONSTANTS
;; =============================================================================

(define-constant CONTRACT-OWNER tx-sender)
(define-constant ERR-NOT-AUTHORIZED         (err u100))
(define-constant ERR-CREDENTIAL-NOT-FOUND   (err u101))
(define-constant ERR-CREDENTIAL-EXPIRED     (err u102))
(define-constant ERR-CREDENTIAL-EXISTS      (err u103))
(define-constant ERR-INVALID-PROOF          (err u104))
(define-constant ERR-ORACLE-NOT-FOUND       (err u105))
(define-constant ERR-INVALID-COMMITMENT     (err u106))
(define-constant ERR-COOLDOWN-ACTIVE        (err u107))
(define-constant ERR-INSUFFICIENT-SCORE     (err u108))

;; Credential lifetime in blocks (~30 days at ~144 blocks/day)
(define-constant CREDENTIAL-TTL             u4320)

;; Minimum blocks between credential refreshes (~1 day)
(define-constant REFRESH-COOLDOWN           u144)

;; Reputation score bounds
(define-constant MAX-REPUTATION-SCORE       u1000)
(define-constant MIN-LENDING-SCORE          u300)
(define-constant MIN-VOTING-SCORE           u200)

;; Reward for honest on-chain behavior (reputation mining)
(define-constant REPUTATION-MINE-REWARD     u10)


;; =============================================================================
;; DATA MAPS AND VARS
;; =============================================================================

;; Global counters
(define-data-var total-credentials uint u0)
(define-data-var total-oracles      uint u0)

;; Commitment Ring: maps a user's pseudonymous commitment hash to their
;; identity anchor. The commitment is a keccak256-style hash of off-chain
;; identity data -- never stored in plaintext.
(define-map commitment-rings
  { commitment: (buff 32) }
  {
    owner:          principal,
    created-at:     uint,
    is-active:      bool
  }
)

;; Temporal Validator: stores time-locked ZK credential proofs per principal.
;; Each credential has an expiry block and a proof hash for verification.
(define-map temporal-credentials
  { holder: principal }
  {
    proof-hash:       (buff 32),   ;; hash of the ZK proof submitted off-chain
    commitment:       (buff 32),   ;; links back to the commitment ring
    issued-at:        uint,        ;; block height of issuance
    expires-at:       uint,        ;; block height of expiry
    last-refresh:     uint,        ;; block height of last refresh
    credential-tier:  uint         ;; 1=basic, 2=verified, 3=institutional
  }
)

;; Reputation Oracle: anonymous trustworthiness scores per principal.
;; Scores accrue via reputation mining (honest on-chain behavior).
(define-map reputation-scores
  { holder: principal }
  {
    score:            uint,
    last-mined:       uint,   ;; block height of last mining event
    total-actions:    uint    ;; lifetime count of scored actions
  }
)

;; Approved oracle operators who may submit reputation updates
(define-map approved-oracles
  { oracle: principal }
  { is-active: bool }
)

;; Cross-chain bridge registry: tracks verified identities bridged
;; to other protocols (keyed by protocol identifier string)
(define-map bridge-registry
  { holder: principal, protocol-id: (string-ascii 32) }
  {
    bridged-at:    uint,
    proof-hash:    (buff 32),
    is-valid:      bool
  }
)


;; =============================================================================
;; PRIVATE HELPERS
;; =============================================================================

;; Returns true if a credential exists and has not expired at the current block.
(define-private (credential-valid? (holder principal))
  (match (map-get? temporal-credentials { holder: holder })
    cred (and (get is-active
                (default-to { is-active: false }
                  (map-get? commitment-rings { commitment: (get commitment cred) })))
              (<= block-height (get expires-at cred)))
    false
  )
)

;; Returns the current reputation score for a principal, defaulting to 0.
(define-private (get-score (holder principal))
  (default-to u0
    (get score (map-get? reputation-scores { holder: holder })))
)

;; Clamps a value to [0, MAX-REPUTATION-SCORE].
(define-private (clamp-score (raw uint))
  (if (> raw MAX-REPUTATION-SCORE)
    MAX-REPUTATION-SCORE
    raw
  )
)


;; =============================================================================
;; COMMITMENT RING -- IDENTITY ANCHORING
;; =============================================================================

;; Register a new commitment hash as an identity anchor.
;; The commitment must be a 32-byte hash derived entirely off-chain
;; from the user's private identity data (never transmitted here).
(define-public (register-commitment (commitment (buff 32)))
  (begin
    (asserts! (is-none (map-get? commitment-rings { commitment: commitment }))
              ERR-CREDENTIAL-EXISTS)
    (map-set commitment-rings
      { commitment: commitment }
      {
        owner:      tx-sender,
        created-at: block-height,
        is-active:  true
      }
    )
    (ok true)
  )
)

;; Revoke an existing commitment (e.g. key rotation or compromise response).
;; Any linked credential is implicitly invalidated since credential-valid?
;; checks the commitment's is-active flag.
(define-public (revoke-commitment (commitment (buff 32)))
  (let ((ring (unwrap! (map-get? commitment-rings { commitment: commitment })
                        ERR-CREDENTIAL-NOT-FOUND)))
    (asserts! (is-eq (get owner ring) tx-sender) ERR-NOT-AUTHORIZED)
    (map-set commitment-rings
      { commitment: commitment }
      (merge ring { is-active: false })
    )
    (ok true)
  )
)


;; =============================================================================
;; TEMPORAL VALIDATORS -- TIME-LOCKED CREDENTIAL ISSUANCE
;; =============================================================================

;; Issue a new time-locked credential for tx-sender.
;; `proof-hash`  : 32-byte hash of the off-chain ZK proof.
;; `commitment`  : must be a previously registered, active commitment owned
;;                 by tx-sender.
;; `tier`        : credential tier (1, 2, or 3).
(define-public (issue-credential
    (proof-hash (buff 32))
    (commitment  (buff 32))
    (tier        uint))
  (let (
    (ring (unwrap! (map-get? commitment-rings { commitment: commitment })
                   ERR-INVALID-COMMITMENT))
  )
    ;; Caller must own the commitment
    (asserts! (is-eq (get owner ring) tx-sender) ERR-NOT-AUTHORIZED)
    (asserts! (get is-active ring)                ERR-INVALID-COMMITMENT)
    ;; No duplicate active credential
    (asserts! (is-none (map-get? temporal-credentials { holder: tx-sender }))
              ERR-CREDENTIAL-EXISTS)
    ;; Tier must be 1, 2, or 3
    (asserts! (and (>= tier u1) (<= tier u3))     ERR-INVALID-PROOF)

    (map-set temporal-credentials
      { holder: tx-sender }
      {
        proof-hash:      proof-hash,
        commitment:      commitment,
        issued-at:       block-height,
        expires-at:      (+ block-height CREDENTIAL-TTL),
        last-refresh:    block-height,
        credential-tier: tier
      }
    )
    (var-set total-credentials (+ (var-get total-credentials) u1))
    (ok true)
  )
)

;; Refresh an existing credential before it expires, resetting the TTL.
;; A cooldown prevents spam refreshes.
(define-public (refresh-credential (new-proof-hash (buff 32)))
  (let ((cred (unwrap! (map-get? temporal-credentials { holder: tx-sender })
                        ERR-CREDENTIAL-NOT-FOUND)))
    ;; Credential must still be live to be refreshable
    (asserts! (<= block-height (get expires-at cred)) ERR-CREDENTIAL-EXPIRED)
    ;; Enforce cooldown window
    (asserts! (>= block-height
                  (+ (get last-refresh cred) REFRESH-COOLDOWN))
              ERR-COOLDOWN-ACTIVE)

    (map-set temporal-credentials
      { holder: tx-sender }
      (merge cred {
        proof-hash:   new-proof-hash,
        expires-at:   (+ block-height CREDENTIAL-TTL),
        last-refresh: block-height
      })
    )
    (ok true)
  )
)

;; Revoke and remove the caller's credential entirely.
(define-public (revoke-credential)
  (begin
    (asserts! (is-some (map-get? temporal-credentials { holder: tx-sender }))
              ERR-CREDENTIAL-NOT-FOUND)
    (map-delete temporal-credentials { holder: tx-sender })
    (ok true)
  )
)


;; =============================================================================
;; REPUTATION ORACLE -- ANONYMOUS TRUSTWORTHINESS SCORES
;; =============================================================================

;; Register or deactivate an approved oracle operator (owner only).
(define-public (set-oracle (oracle principal) (active bool))
  (begin
    (asserts! (is-eq tx-sender CONTRACT-OWNER) ERR-NOT-AUTHORIZED)
    (map-set approved-oracles { oracle: oracle } { is-active: active })
    (ok true)
  )
)

;; Oracle-submitted reputation update for a target principal.
;; `delta`    : unsigned score change to add.
;; `is-slash` : if true, subtract delta (slashing for bad behavior).
(define-public (update-reputation
    (target   principal)
    (delta    uint)
    (is-slash bool))
  (let (
    (oracle-entry (unwrap! (map-get? approved-oracles { oracle: tx-sender })
                           ERR-ORACLE-NOT-FOUND))
    (current (default-to
               { score: u0, last-mined: u0, total-actions: u0 }
               (map-get? reputation-scores { holder: target })))
  )
    (asserts! (get is-active oracle-entry) ERR-NOT-AUTHORIZED)
    (let ((new-score
            (if is-slash
              (if (>= (get score current) delta)
                (- (get score current) delta)
                u0)
              (clamp-score (+ (get score current) delta)))))
      (map-set reputation-scores
        { holder: target }
        {
          score:         new-score,
          last-mined:    block-height,
          total-actions: (+ (get total-actions current) u1)
        }
      )
      (ok new-score)
    )
  )
)

;; Reputation mining: any principal with a valid credential may call this
;; once per REFRESH-COOLDOWN period to earn a small reputation reward.
;; This incentivizes honest, consistent on-chain participation.
(define-public (mine-reputation)
  (let (
    (rep (default-to
           { score: u0, last-mined: u0, total-actions: u0 }
           (map-get? reputation-scores { holder: tx-sender })))
  )
    (asserts! (credential-valid? tx-sender) ERR-CREDENTIAL-NOT-FOUND)
    (asserts! (>= block-height
                  (+ (get last-mined rep) REFRESH-COOLDOWN))
              ERR-COOLDOWN-ACTIVE)

    (let ((new-score (clamp-score (+ (get score rep) REPUTATION-MINE-REWARD))))
      (map-set reputation-scores
        { holder: tx-sender }
        {
          score:         new-score,
          last-mined:    block-height,
          total-actions: (+ (get total-actions rep) u1)
        }
      )
      (ok new-score)
    )
  )
)


;; =============================================================================
;; CROSS-CHAIN BRIDGE REGISTRY
;; =============================================================================

;; Register a verified identity bridge to an external protocol.
;; Requires a valid, unexpired credential.
(define-public (bridge-identity
    (protocol-id (string-ascii 32))
    (proof-hash  (buff 32)))
  (begin
    (asserts! (credential-valid? tx-sender) ERR-CREDENTIAL-NOT-FOUND)
    (map-set bridge-registry
      { holder: tx-sender, protocol-id: protocol-id }
      {
        bridged-at: block-height,
        proof-hash: proof-hash,
        is-valid:   true
      }
    )
    (ok true)
  )
)

;; Invalidate a bridge entry (e.g. on credential revocation or key rotation).
(define-public (revoke-bridge (protocol-id (string-ascii 32)))
  (let ((entry (unwrap! (map-get? bridge-registry
                                   { holder: tx-sender, protocol-id: protocol-id })
                         ERR-CREDENTIAL-NOT-FOUND)))
    (map-set bridge-registry
      { holder: tx-sender, protocol-id: protocol-id }
      (merge entry { is-valid: false })
    )
    (ok true)
  )
)


;; =============================================================================
;; DEFI COMPLIANCE GATES (READ-ONLY)
;; =============================================================================

;; Returns true if a principal may participate in a compliant lending protocol.
;; Requires: valid unexpired credential (any tier) + minimum reputation score.
(define-read-only (can-access-lending (holder principal))
  (and (credential-valid? holder)
       (>= (get-score holder) MIN-LENDING-SCORE))
)

;; Returns true if a principal may participate in anonymous verified voting.
;; Requires: valid credential of tier >= 2 + minimum reputation score.
(define-read-only (can-access-voting (holder principal))
  (match (map-get? temporal-credentials { holder: holder })
    cred (and (credential-valid? holder)
              (>= (get credential-tier cred) u2)
              (>= (get-score holder) MIN-VOTING-SCORE))
    false
  )
)

;; Returns true if a cross-chain bridge entry is currently valid.
(define-read-only (is-bridge-valid (holder principal) (protocol-id (string-ascii 32)))
  (match (map-get? bridge-registry { holder: holder, protocol-id: protocol-id })
    entry (get is-valid entry)
    false
  )
)


;; =============================================================================
;; READ-ONLY GETTERS
;; =============================================================================

(define-read-only (get-credential (holder principal))
  (map-get? temporal-credentials { holder: holder })
)

(define-read-only (get-commitment (commitment (buff 32)))
  (map-get? commitment-rings { commitment: commitment })
)

(define-read-only (get-reputation (holder principal))
  (default-to { score: u0, last-mined: u0, total-actions: u0 }
    (map-get? reputation-scores { holder: holder }))
)

(define-read-only (get-total-credentials)
  (var-get total-credentials)
)

(define-read-only (is-credential-valid (holder principal))
  (credential-valid? holder)
)
