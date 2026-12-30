# Triangle inequality for the vectors of principal angles

Let $X$, $Y$ and $Z$ be subspaces of $\mathbb C^d$ of the same dimension $r$, and let $\theta(\cdot,\cdot)$ be the vectors of their [principal angles](principal-angles-of-two-subspaces.md), each listed in decreasing order. Then for every $k=1,\ldots,r$

$$
\sum_{i=1}^k\theta_i(X,Z)\le\sum_{i=1}^k\theta_i(X,Y)+\sum_{i=1}^k\theta_i(Y,Z).
$$

In the language of majorization, $\theta(X,Z)$ is weakly submajorized by $\theta(X,Y)+\theta(Y,Z)$. The case $k=1$ is the triangle inequality for the largest principal angle.

## Depends on

- [Principal angles of two subspaces of the same dimension](principal-angles-of-two-subspaces.md)

## Proof depends on

- [Principal angles of two subspaces of the same dimension](principal-angles-of-two-subspaces.md), for principal bases
- [Eigenvalue arguments of a product of unitary matrices](../../../eigenvalues-and-canonical-forms/spectral-radius-eigenvalue-location-and-spectral-variation/eigenvalue-arguments-of-a-product-of-unitary-matrices.md), applied to products of two reflections

## Expansion

The proof reads the angles from the eigenvalues $e^{\pm2i\theta_i}$ of the product of the reflections in two subspaces. A source check compares the statement with the cited article, including the scope: complex scalars, and all $k\le r$.

## Sources

- L. Qiu, Y. Zhang and C.-K. Li, *Unitarily invariant metrics on the Grassmann space*, SIAM Journal on Matrix Analysis and Applications 27 (2005), 507–531 (not read; unverified), as background.

The proof is derived here.
