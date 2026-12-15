# Signaling Game

A signaling game with finitely many sender types. Chance draws the sender's type `t : T`
with probability `prior t`; the sender observes `t` and sends a message `m : M`; the receiver
observes only `m` and chooses a response `r : R`. The terminal history `(t, m, r)` pays
`senderPayoff t m r` to the sender and `receiverPayoff t m r` to the receiver. Only `T` is
assumed finite here; results that sum over messages add `[Fintype M]`.
