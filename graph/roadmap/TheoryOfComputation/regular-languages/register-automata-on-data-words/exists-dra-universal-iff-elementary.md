# Theorem 4 automaton with Section 9 bounds

For an unambiguous equality-register automaton
`A` of size `n = Nat.card Q + r + 1` whose reachable configurations all have nonempty languages,
there is a syntactic deterministic register automaton with a positive number of registers at most
`2 ^ truncRegisterExponent n` and at most `2 ^ (2 ^ truncDRAConfigExponent n)` orbits of
configurations, recognizing a sublanguage of `L(A)`, which is universal iff `A` is universal.
