# Singular manifolds in unoriented bordism

Let $X$ be a topological space, $k\in\mathbb{N}\cup\{\infty,\omega\}$ and $I$ a model with corners on a finite-dimensional real normed vector space. A singular manifold on $X$ is a pair $(M,f)$ of a compact $C^k$ manifold $M$ modelled on $I$ without boundary and a continuous map $f:M\to X$.

## Idea

The word "singular" is used as in singular homology, where a singular simplex is any continuous map from a simplex into $X$: the map $f$ may be very far from an embedding. A closed curve in $X$, seen as a circle with a map to $X$, is a singular $1$-manifold on $X$.

Singular manifolds are the cycles of bordism theory. Two of them are bordant when together they form the boundary of a compact manifold with a map to $X$ extending both maps; the classes form the bordism groups of $X$, and when $X$ is a point one recovers the bordism groups of closed manifolds. Keeping the model $I$ as data lets one take disjoint unions of singular manifolds over the same model.

## Statements

- [Singular manifold](singular-manifold.md) — the definition.

## Sources

- Mathlib, [`SingularManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Bordism.lean#L111 "SingularManifold").
