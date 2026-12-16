# Lie algebra of a Lie group

Let $G$ be a group with charts modelled by a model with corners $I$ on a normed space $E$ over a nontrivially normed field $\mathbb{k}$. Its Lie algebra is the tangent space $T_1G$ at the identity. Each $v\in T_1G$ gives the vector field $X_v(g)=D(L_g)_1(v)$ obtained by differentiating the left translations $L_g(h)=gh$, and the bracket of $v$ and $w$ is the Lie bracket of vector fields $[X_v,X_w]$ evaluated at $1$. When $G$ is a Lie group of class $C^3$ if $\mathbb{k}$ is isomorphic to $\mathbb{R}$ or $\mathbb{C}$ by a norm-preserving field isomorphism, and analytic otherwise, each $X_v$ is invariant under left translations; if moreover $E$ is complete, this bracket makes $T_1G$ a Lie algebra over $\mathbb{k}$.

## Idea

The Lie algebra is the linearisation of a Lie group at its identity. A tangent vector $v$ at $1$ spreads over the whole group by left translation into the vector field $X_v$, and the Lie bracket of these fields measures how the corresponding infinitesimal motions fail to commute. Left translation preserves brackets, so the bracket of two left-invariant fields is again left-invariant and is determined by its value at the identity; this is what lets the Jacobi identity for vector fields pass to the bracket on $T_1G$.

For $G=GL_n(\mathbb{R})$, the tangent space at the identity is the space $M_n(\mathbb{R})$ of all square matrices, $X_A(g)=gA$, and the bracket is the commutator $AB-BA$. The Lie algebra keeps a remarkable amount of information: for connected Lie groups it determines the group locally.

## Statements

- [The Lie algebra as the tangent space at the identity](tangent-space-at-the-identity.md) — the underlying vector space.
- [Vector field obtained by differentiating left translations](left-invariant-vector-field-of-a-vector.md) — spreading a vector at the identity over the group, used to define the bracket.
- [Lie algebra structure on the tangent space at the identity](lie-algebra-structure-at-the-identity.md) — the bracket satisfies the Lie algebra axioms.

## In Mathlib

- [Each $X_v$ is invariant under left translations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L122 "mpullback_mulInvariantVectorField"): pulling $X_v$ back along any left translation gives $X_v$, for a Lie group of class $C^3$ over $\mathbb{R}$ or $\mathbb{C}$ and analytic otherwise.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L56 "GroupLieAlgebra").
