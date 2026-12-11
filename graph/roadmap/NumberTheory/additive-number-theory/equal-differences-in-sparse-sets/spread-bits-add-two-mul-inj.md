# Spread Bits add two mul inj

Unique representation: if
`spreadBits s₁ + 2 * spreadBits t₁ = spreadBits s₂ + 2 * spreadBits t₂` then `s₁ = s₂` and
`t₁ = t₂`. This is the statement that every integer is the sum of one element of
each of Ruzsa's two sets in at most one way: the digits of the two summands occupy disjoint places,
so no carries occur. The proof peels off the lowest two binary places, which are
`s % 2 + 2 * (t % 2) < 4`, and applies induction to `s / 2` and `t / 2`.
