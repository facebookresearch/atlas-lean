# First-order modal logics of (ℚ, ≤), (ℚ, <), (ℝ, ≤) and (ℝ, <) are Σ⁰₁-hard with two variables, one monadic letter and one proposition letter

Let $\leq$ and $<$ be the usual orders of the rationals $\mathbb{Q}$ and of the reals $\mathbb{R}$. Rybakov and Shkatov state (Corollary 5.3, p. 20) that each of the eight [logics of single frames](../first-order-modal-logics-of-linear-frames.md), with expanding or with constant domains,

$$
\mathbf{L}(\mathbb{Q}, \leq),\ \mathbf{L}_c(\mathbb{Q}, \leq),\ \mathbf{L}(\mathbb{Q}, <),\ \mathbf{L}_c(\mathbb{Q}, <),\ \mathbf{L}(\mathbb{R}, \leq),\ \mathbf{L}_c(\mathbb{R}, \leq),\ \mathbf{L}(\mathbb{R}, <),\ \mathbf{L}_c(\mathbb{R}, <),
$$

is $\Sigma^0_1$-hard in the [two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md): every set of natural numbers in the class [$\Sigma_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) is many-one reducible, by a total computable function, to the set of formulas of that language that belong to the logic. In the source the corollary follows from Theorem 5.2 (Section 6, p. 21), whose printed proof has a gap at the elimination of the binary letter (proof of Lemma 3.2, p. 12), for the element of Lemma 3.1's model that bears no tile (p. 10).

## Remarks

The source's claims beyond the statement above. The page reads hardness with many-one reductions, as for [Theorem 5.2](satisfiability-is-pi-0-1-hard-over-linear-orders.md).

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)
- [The two-variable language with one monadic and one proposition letter](two-variable-language-with-one-monadic-and-one-proposition-letter.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Satisfiability is Π⁰₁-hard for logics between $\mathbf{L}(W, R)$ and $\mathbf{L}_c(W, R)$ of a linear order with an infinite ascending chain](satisfiability-is-pi-0-1-hard-over-linear-orders.md)
- [The modal successor test on natural-number columns](modal-successor-test-on-natural-number-columns.md)
- [Exact separator counts decode the monadic predicates](exact-separator-counts-decode-the-monadic-predicates.md)

## Expansion

The [modal successor test](modal-successor-test-on-natural-number-columns.md) verifies the binary-letter substitution on natural-number columns and identifies the missing case $(-1,0)$. The [separator-count decoding](exact-separator-counts-decode-the-monadic-predicates.md) shows how the next construction reads the predicate interpretations supplied to it; it does not supply the missing witness. The remaining obligation is to justify binary-letter elimination at the untiled element in a proof of Theorem 5.2, or directly for the rational and real frames with both orders and both domain conventions.

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 5, Corollary 5.3, p. 20.
