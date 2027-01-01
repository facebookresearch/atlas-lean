# The twice-rounded product ⌊βn⌊αn⌉⌉

Write $\lfloor x\rceil=\lfloor x+1/2\rfloor$ for the nearest integer to a real number $x$. Here $\lfloor y\rfloor$ is the greatest integer at most $y$, so a tie goes to the larger integer.

For real $\alpha,\beta$, the [generalized polynomial](generalized-polynomials.md) used in Konieczny's Theorem A is the map $g_{\alpha,\beta}:\mathbb Z\to\mathbb Z$ given by

$$
g_{\alpha,\beta}(n)=\bigl\lfloor\beta n\lfloor\alpha n\rceil\bigr\rceil.
$$

The inner rounding applies to $\alpha n$ alone. The outer rounding applies to the product of $\beta n$ with that integer.

## Depends on

- [Generalized polynomials on the integers](generalized-polynomials.md)
- [Nearest-integer rounding with ties toward positive infinity](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/rounding-with-ties-towards-the-ceiling/statement.md)

## Proof depends on

None.

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §1.2, p. 1:2, convention before Theorem A and (1.3); Notation, p. 1:6; §3.1, (3.1).
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [rounding convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Round.lean#L174-L183), `round_eq` and `round_eq_iff` applied to the reals.
