# An instance of ETR-INV with one solution at a given algebraic number

For every real number $\alpha$ that is [algebraic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md) over $\mathbb Q$ there are an instance $\Phi$ of [ETR-INV](the-problem-etr-inv.md) with exactly one solution, a variable $x_1$ of $\Phi$, and rational numbers $a\ne0$ and $b$, such that $x_1=a\alpha+b$ in this solution.

The number $a$ can be taken as a positive integer.

## Depends on

- [The problem ETR-INV](the-problem-etr-inv.md)
- [Algebraic element](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md)

## Proof depends on

- [Arithmetic of small numbers in ETR-INV](arithmetic-of-small-numbers-in-etr-inv.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), Mathlib's `Polynomial.card_roots'`, for the finitely many real roots
- [The rationals embed densely into the real line](../../../Topology/ordered-topological-spaces/the-rational-numbers-as-a-dense-subspace-of-the/the-rationals-embed-densely-into-the-real-line.md), for a rational number near $\alpha$

## Expansion

Compare the statement with the way in which the cited article passes from a polynomial equation to ETR-INV.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:10.1145/3486220, in the numbering of arXiv:1704.06969v4, Theorem 46, p. 57, and the proof of Theorem 2, p. 58: background, for instances whose solutions contain a given algebraic number.
- The statement in this form and its proof are derived here.
