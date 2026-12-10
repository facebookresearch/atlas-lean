# Left-invariant derivations

Let $\mathbb{k}$ be a nontrivially normed field and $G$ a monoid that is a $C^\infty$ manifold, modelled by a model with corners $I$ on a normed space over $\mathbb{k}$, with $C^\infty$ multiplication. A left-invariant derivation of $G$ is a $\mathbb{k}$-linear derivation $X$ of the algebra $C^\infty(G)$ of $C^\infty$ functions $G\to\mathbb{k}$ that commutes with left translations in the sense that $X(f\circ L_g)(1)=(Xf)(g)$ for every $g\in G$ and every $f\in C^\infty(G)$, where $L_g(h)=gh$.

## Idea

To find $(Xf)(g)$, translate the input function by $g$ and apply the
derivation at the identity. This definition uses left multiplication but never
requires $g$ to have an inverse.

## Statements

- [Left-invariant derivation](left-invariant-derivation.md) — the definition.
- [Left translation commutes with a left-invariant derivation](commutation-with-left-translation.md)
- [The bracket of left-invariant derivations](commutator.md)

## Background

- [Rings of smooth functions](../rings-of-smooth-functions/README.md)

## In Mathlib

- [The Lie algebra structure on left-invariant derivations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L256 "LeftInvariantDerivation.instLieAlgebra").

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L46 "LeftInvariantDerivation").
