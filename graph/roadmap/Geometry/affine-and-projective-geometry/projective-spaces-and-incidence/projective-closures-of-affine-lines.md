# Projective closures of affine lines

Let $V$ be a left vector space over a division ring $D$, of any dimension. An *affine line* of $V$ is a set $\ell=v+Du$ with $v,u\in V$ and $u\ne 0$; the one-dimensional subspace $Du$ is determined by $\ell$ and is its *direction*. In $V\times D$, with the coordinatewise operations, put

$$
\bar\ell=D(v,1)+D(u,0).
$$

1. The subspace $\bar\ell$ is two-dimensional and depends only on the set $\ell$. The one-dimensional subspaces contained in it are the affine points $D(x,1)$ with $x\in\ell$ and exactly one point at infinity, $D(u,0)$.
2. The map $\ell\longmapsto\bar\ell$ is a bijection from the affine lines of $V$ onto the two-dimensional subspaces of $V\times D$ that are not contained in $V\times\{0\}$.

So every line of $\mathbb P(V\times D)$ either consists of points at infinity or is the closure of exactly one affine line, and the closures of two affine lines have the same point at infinity if and only if the two lines have the same direction.

## Depends on

- [Affine points and points at infinity](affine-points-and-points-at-infinity.md)
- [Projective space of a vector space over a division ring](projective-space-of-a-vector-space.md)

## Proof depends on

- [A linearly independent family of as many vectors as the dimension spans the space](../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md), for a subspace $\bar\ell$ spanned by an affine point and a point at infinity

## Expansion

Compare the statement with a published account of affine and projective spaces over a division ring that need not be commutative, and cite it with an exact locator.

## Sources

- E. Artin, [*Geometric Algebra*](https://doi.org/10.1002/9781118164518), Interscience, 1957, Ch. II, §10, pp. 80–84, for the projective space of a left vector space over a division ring.
- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967, Ch. 1, §1, Propositions 1.2–1.3, pp. 6–10, for the completion of an affine plane by points at infinity.
- The statement in this form, for $V$ of any dimension, and its proof are derived here.
