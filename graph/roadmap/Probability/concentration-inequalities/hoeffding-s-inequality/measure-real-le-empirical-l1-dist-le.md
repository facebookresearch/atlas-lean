# L¹ deviation inequality for the empirical distribution

Let `α` be a finite type with
decidable equality and `k` elements, carrying a σ-algebra in which singletons are measurable, and
let `X 0, …, X (n - 1)` be independent random variables on a probability space, each with law
`ν`. Then for every `ε ≥ 0`, the probability that the `L¹` distance from the empirical
frequencies of `X 0, …, X (n - 1)` to the cell probabilities `ν {a}` is at least `ε` is at most
`2 ^ k * exp (-(n * ε ^ 2 / 2))`.

## Sources

- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for the L1 deviation of the empirical distribution*, HP Laboratories technical report HPL-2003-97 (R.1) (2003), Theorem 2.1, bound (8), with `φ(π_P) ≥ 2` (Proposition 4.3), there with the factor `2 ^ k - 2`; the proof here combines the union bound of its Section 4 with Hoeffding's inequality (W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. 58 (1963), 13–30, Theorem 2).
