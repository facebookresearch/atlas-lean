# Extending norm bounds from a spherical net

Let $k\ge 1$ be an integer. Write $|\cdot|$ for the Euclidean norm on $\mathbb R^k$ and let $\|\cdot\|$ be any norm. Let $0<\delta<1$, $M>0$ and $\gamma>0$. Suppose $N$ is a finite subset of the Euclidean unit sphere such that each unit vector has Euclidean distance at most $\delta$ from some point of $N$. If

$$
M(1-\gamma)\le\|\psi\|\le M(1+\gamma)\qquad(\psi\in N),
$$

then every Euclidean unit vector $\theta$ satisfies

$$
\frac{M(1-\gamma-2\delta)}{1-\delta}\le\|\theta\|\le\frac{M(1+\gamma)}{1-\delta}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md): use homogeneity and the triangle inequality for $\|\cdot\|$.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the Euclidean unit sphere is compact.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): use the maximum of the given norm on the Euclidean unit sphere.

## Sources

- Keith Ball, [*An Elementary Introduction to Modern Convex Geometry*](https://library.slmath.org/books/Book31/files/ball.pdf), in *Flavors of Geometry*, MSRI Publications 31 (1997), Lecture 9, Lemma 9.2 and proof, p. 49.
- Mathlib, [`LinearMap.continuous_of_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L287-L289), for continuity of the identity from Euclidean space to the given normed space.
