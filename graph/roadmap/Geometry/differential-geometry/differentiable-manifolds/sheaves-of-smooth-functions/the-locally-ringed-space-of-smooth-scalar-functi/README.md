# The locally ringed space of smooth scalar functions

Let $k$ be a nontrivially normed field, and $M$ a charted topological space in the same universe as $k$. Fix a model with corners for its charts in a normed $k$-space. The associated locally ringed space has underlying space $M$ and structure sheaf $\mathcal O_M$. For each open $U\subseteq M$, the ring $\mathcal O_M(U)$ consists of smooth ($C^\infty$) functions $U\to k$, with pointwise addition, negation and multiplication, constant zero and one, and restriction of functions on passing to smaller opens. At every $x\in M$ its ring of germs $\mathcal O_{M,x}$ is local, that is, it has a unique maximal ideal. The construction itself only uses the given charted structure and model.

## Idea

A smooth function can vanish away from $x$ without spoiling invertibility of its germ at $x$. If its value at $x$ is nonzero, shrink to a neighbourhood on which it stays nonzero and take its reciprocal there. This explains why the stalk detects behavior at one point, not global invertibility of the original section.

Source: Mathlib, [`ChartedSpace.locallyRingedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L132 "ChartedSpace.locallyRingedSpace").

## Statements

- [The smooth structure sheaf and its local stalks](statement.md)
- [A smooth scalar germ is a unit exactly when its value is nonzero](a-smooth-scalar-germ-is-a-unit-exactly-when-its.md) — This gives the unit test that explains locality of the structure sheaf's stalks.

## Background

- [Smooth map between manifolds](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/README.md)

## In Mathlib

- [`smoothSheafCommRing.instLocalRing_stalk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L121 "smoothSheafCommRing.instLocalRing_stalk") — The local-ring instance supplies the stalk condition in this construction.
