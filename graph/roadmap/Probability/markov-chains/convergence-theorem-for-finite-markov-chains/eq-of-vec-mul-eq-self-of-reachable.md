# Unique stationary vector of a stochastic matrix with a state reachable from all

Let `P`
be row-stochastic and `r` a state reached from every state with positive probability: for every
state `i` there is `n` with `0 < (P ^ n) i r`. Any two vectors `w`, `w'` of total mass `1` with
`w ᵥ* P = w` and `w' ᵥ* P = w'` are equal; they need not be nonnegative.

## Sources

- derived here: a cluster point `L` of the Abel resolvent at `0⁺` has `P * L = L`, so its columns are harmonic and hence constant (`eq_of_mulVec_eq_self_of_reachable`), and `w = w ᵥ* L` is the common row of `L`. Compare Levin, Peres and Wilmer, Corollary 1.17, for irreducible chains.
