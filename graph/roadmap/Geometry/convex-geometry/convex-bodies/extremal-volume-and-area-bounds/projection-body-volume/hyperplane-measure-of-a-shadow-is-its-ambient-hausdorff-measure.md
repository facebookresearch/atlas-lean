# The measure of a shadow in its hyperplane is its ambient Hausdorff measure

Let $n\ge 2$ and let $u\in\mathbb R^n$ be a unit vector. Let $i_u:u^\perp\to\mathbb R^n$ be the inclusion, $\lambda_{u^\perp}$ Lebesgue measure in orthonormal coordinates on the $(n-1)$-dimensional inner product space $u^\perp$, and $\mathcal H_E^{n-1}$ the [Euclidean Hausdorff measure](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md) of dimension $n-1$ on $\mathbb R^n$. Then for every Borel set $A\subseteq u^\perp$

$$
\lambda_{u^\perp}(A)=\mathcal H_E^{n-1}\bigl(i_u(A)\bigr).
$$

In particular, for a compact convex set $K\subset\mathbb R^n$ and the orthogonal projection $p_u:\mathbb R^n\to u^\perp$, the set $p_u(K)$ is compact, and its brightness $b_K(u)$ is the same for both measures.

## Depends on

- [Euclidean normalisation of Hausdorff measure](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md)

## Proof depends on

- [Volume in orthonormal coordinates](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md), for $\lambda_{u^\perp}$ as the Euclidean Hausdorff measure of $u^\perp$
- [Hausdorff measure of an isometric image](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md), for the inclusion $i_u$

## Expansion

The proof compares both sides with the Euclidean Hausdorff measure of $u^\perp$ with its own metric. A source check compares the statement with the cited book.

## Sources

- R. J. Gardner, *Geometric Tomography*, 2nd ed., Encyclopedia of Mathematics and its Applications 58, Cambridge University Press, 2006, Chapter 4 (not read; unverified), for brightness functions and projection bodies, as background.

The statement in this form and its proof are derived here.
