# Superpolynomial lower bound for affine PSD lifts of perfect matching

For every real $C>0$ there is a natural number $n_0\ge4$ such that, for every even $n\ge n_0$, every affine PSD lift of the perfect-matching polytope of the complete graph $K_n$ has order $r$ satisfying

$$
n^C<r.
$$

Here $n^C$ is the real power. The conclusion is superpolynomial: it does not assert one fixed exponential lower bound.

## Depends on

- [Affine PSD lift of the perfect-matching polytope](affine-psd-lift-of-perfect-matching-polytope.md)

## Proof depends on

- [An affine PSD lift gives a slack PSD factorization](affine-psd-lift-gives-slack-factorization.md)
- [Psd Rank](psd-rank.md)
- [Superpolynomial PSD rank of perfect-matching slack](perfect-matching-slack-psd-rank.md)

## Proof outline

The lift-to-factorization theorem bounds the PSD rank of the unshifted perfect-matching slack matrix by the lift order. The PSD-rank lower bound eventually exceeds $n^C$ at every even size. The existence of a factorization also forces the lift order to be positive, so the positive-order convention in the PSD rank applies.

## Sources

- OpenAI Math, commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), [`OAI.PerfectMatchingPSD.affine_lift_lower_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingPSD/AffineLift.lean#L11-L22), a theorem checked with `leanprover/lean4:v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- [Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatchingAffineLift.lean#L27-L32).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/126.md).
