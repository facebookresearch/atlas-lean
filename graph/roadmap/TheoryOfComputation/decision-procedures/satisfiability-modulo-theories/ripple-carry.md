# Ripple-carry carries

`rippleCarry a b k` is the proposition expressing the carry
into bit position `k` when adding the `w`-bit vectors of propositions `a` and `b` with a
ripple-carry adder: carry `0` is falsum, and carry `k + 1` is the majority of the two
operand bits at `k` and the carry at `k` (positions at or above `w` contribute no new
carry).
