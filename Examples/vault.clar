;; Holds STX for its users and remembers who put in how much.
(define-constant ERR_BALANCE (err u300))
(define-data-var total uint u0)
(define-map balances principal uint)

(define-read-only (get-balance (owner principal))
  (default-to u0 (map-get? balances owner)))

(define-public (deposit (amount uint))
  (begin
    (try! (stx-transfer? amount tx-sender current-contract))
    (map-set balances tx-sender (+ (get-balance tx-sender) amount))
    (var-set total (+ (var-get total) amount))
    (ok true)))

(define-public (withdraw (amount uint))
  (let ((owner tx-sender) (balance (get-balance owner)))
    (asserts! (>= balance amount) ERR_BALANCE)
    (try! (as-contract? ((with-stx amount))
      (try! (stx-transfer? amount tx-sender owner))))
    (map-set balances owner (- balance amount))
    (var-set total (- (var-get total) amount))
    (ok true)))
