# Left-invariant derivations

Let $\mathbb{k}$ be a nontrivially normed field and $G$ a monoid that is a $C^\infty$ manifold, modelled by a model with corners $I$ on a normed space over $\mathbb{k}$, with $C^\infty$ multiplication. A left-invariant derivation of $G$ is a $\mathbb{k}$-linear derivation $X$ of the algebra $C^\infty(G)$ of $C^\infty$ functions $G\to\mathbb{k}$ that commutes with left translations in the sense that $X(f\circ L_g)(1)=(Xf)(g)$ for every $g\in G$ and every $f\in C^\infty(G)$, where $L_g(h)=gh$.

## Idea

A vector field on a manifold differentiates functions: it sends $f$ to the function whose value at $x$ is the derivative of $f$ in the direction of the field at $x$. This operation is linear and satisfies the Leibniz rule, so it is a derivation of the algebra of smooth functions. Derivations are thus an algebraic stand-in for vector fields.

On a group one singles out the fields that look the same everywhere after left translation. For a derivation this reads: differentiating $f$ at $g$ is the same as differentiating the translated function $f\circ L_g$ at the identity. For a finite-dimensional real Lie group, smooth vector fields correspond to derivations of $C^\infty(G)$, so the left-invariant derivations are the left-invariant vector fields, and their commutator $XY-YX$ gives the classical Lie algebra of $G$.

## Statements

- [Left-invariant derivation](left-invariant-derivation.md) — the definition.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L46 "LeftInvariantDerivation").
