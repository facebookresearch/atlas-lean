# Smooth monoids and smooth rings

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). A $C^n$ manifold $G$ modelled on $I$ has $C^n$ multiplication when its multiplication $G\times G\to G$ is $C^n$; with an associative multiplication with unit this is a $C^n$ monoid. A $C^n$ semiring (in particular a $C^n$ ring) is a semiring that is a $C^n$ manifold modelled on $I$ on which both addition and multiplication are $C^n$.

## Idea

Fixing one input in a smooth multiplication gives a smooth map in the other
input. For a semiring there are two operations to check, addition and
multiplication.

## Statements

- [Smooth multiplication on a manifold](smooth-multiplication-on-a-manifold.md) — the main notion: a $C^n$ manifold whose multiplication is $C^n$.
- [Smooth semiring](smooth-semiring.md) — smooth addition and multiplication together; it covers smooth rings.
- [Left multiplication by a fixed element](left-multiplication.md)
- [A smooth semiring is a topological semiring](topological-semiring.md)

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/Monoid.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Monoid.lean#L66 "ContMDiffMul").
- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/Structures.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Structures.lean#L30 "ContMDiffRing").
