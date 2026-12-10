# Transition

For strategy `σ` at history `h`, `transition σ h` is `PMF.pure h` if the enabled set is empty.
At a non-deadlocked controller history it is `PMF.pure (h.extend M (σ h hc hne))`, where `hc`
and `hne` are the controller and nonemptiness proofs. At a non-deadlocked random history it
is the enabled-move distribution pushed forward by `h.extend M`.
