# Steiner's theorem on projective generation of conics

Over a field of characteristic different from two, a nonempty subset of $\mathbb{P}^2(K)$ is a nondegenerate projective conic through two distinct points $P$ and $Q$ if and only if it is the locus of intersections of corresponding lines under a non-perspective projectivity between the pencils of lines through $P$ and $Q$.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $V$ be a $3$-dimensional $K$-vector space, and let $P, Q \in \mathbb{P}(V)$ be distinct points. Let $\mathcal{L}_P$ and $\mathcal{L}_Q$ denote the pencils of projective lines through $P$ and $Q$ respectively, viewed as projective lines in $\mathbb{P}(V^*)$. A projectivity $\pi : \mathcal{L}_P \to \mathcal{L}_Q$ is **non-perspective** if $\pi(PQ) \ne PQ$.

1. If $C \subset \mathbb{P}(V)$ is a nondegenerate projective conic containing $P$ and $Q$, then the map $\pi : \mathcal{L}_P \to \mathcal{L}_Q$ sending $PX$ ($X \in C \setminus \{P, Q\}$) to $QX$, sending the tangent line to $C$ at $P$ to $PQ$, and sending $PQ$ to the tangent line to $C$ at $Q$ is a non-perspective projectivity such that $C = \{\ell \cap \pi(\ell) : \ell \in \mathcal{L}_P\}$.
2. Conversely, for any non-perspective projectivity $\pi : \mathcal{L}_P \to \mathcal{L}_Q$, the intersection locus $\{\ell \cap \pi(\ell) : \ell \in \mathcal{L}_P\}$ is a nondegenerate projective conic containing $P$ and $Q$.

In particular, five points in $\mathbb{P}(V)$ with no three collinear determine a unique nondegenerate conic, and Pascal's hexagon theorem follows directly from cross-ratio preservation along the pencils.

## Depends on

- [Nondegenerate projective conic and pole-polar duality](nondegenerate-projective-conic.md)
- [Projectivity and projective linear group](../projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Projective invariance and characterization of cross-ratio](../projective-line/projective-invariance-of-cross-ratio.md)

## Proof depends on

- [Nondegenerate projective conic and pole-polar duality](nondegenerate-projective-conic.md)
- [Existence and uniqueness of a projectivity on projective frames](../projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md)
- [Projective invariance and characterization of cross-ratio](../projective-line/projective-invariance-of-cross-ratio.md)

## Sources

- H. S. M. Coxeter, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-6385-2), 2nd ed., Springer, 1987, Ch. 6, §6.5, Theorem 6.51, pp. 74–76.
- M. Berger, [*Geometry II*](https://doi.org/10.1007/978-3-540-93816-3), Springer, 1987, Ch. 14, §14.5, Theorem 14.5.3, pp. 131–133.
- P. Samuel, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-3896-6), Springer, 1988, Ch. III, §3, Theorem 26, p. 86.
