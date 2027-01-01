# The projection body of a convex body is a convex body

Let $n\ge 2$, let $K\subset\mathbb R^n$ be a [convex body](../../../../discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/is-convex-body.md), and for each unit vector $u$ let $p_u:\mathbb R^n\to u^\perp$ be orthogonal projection and $b_K(u)=\lambda_{u^\perp}(p_u(K))$, where $\lambda_{u^\perp}$ is Lebesgue measure in orthonormal coordinates on $u^\perp$. Let

$$
\Pi K=\{x\in\mathbb R^n:\langle u,x\rangle\le b_K(u)\text{ for every unit }u\}.
$$

 Write $\omega_{n-1}$ for the volume of the unit ball of $\mathbb R^{n-1}$. Suppose that $K$ contains a ball of radius $\rho>0$ and is contained in a closed ball of radius $R$. Then:

1. $\omega_{n-1}\rho^{n-1}\le b_K(u)\le\omega_{n-1}R^{n-1}$ and $b_K(-u)=b_K(u)$ for every unit vector $u$;
2. $\Pi K$ is closed, convex and symmetric, $\Pi K=-\Pi K$, and it contains the open ball of radius $\omega_{n-1}\rho^{n-1}$ about $0$ and lies in the closed ball of radius $\omega_{n-1}R^{n-1}$ about $0$.

In particular $\Pi K$ is a convex body.

## Depends on

- [Convex bodies in Euclidean space](../../../../discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/is-convex-body.md)

## Proof depends on

- [The measure of a shadow in its hyperplane is its ambient Hausdorff measure](hyperplane-measure-of-a-shadow-is-its-ambient-hausdorff-measure.md), only to note that the ambient Hausdorff measure of the shadow gives the same values
- Closed half-spaces and intersections: Mathlib's `isClosed_le`, `convex_halfSpace_le`, `isClosed_iInter` and `convex_iInter`
- The orthogonal projection does not increase distances (Mathlib's `orthogonalProjection_norm_le`), and the volume of a ball in a finite-dimensional inner product space (Mathlib's `InnerProductSpace.volume_ball`)

## Expansion

The proof compares the shadow of $K$ with the shadows of the two balls. A source check compares the statement with the cited book.

## Sources

- R. J. Gardner, *Geometric Tomography*, 2nd ed., Encyclopedia of Mathematics and its Applications 58, Cambridge University Press, 2006, Chapter 4 (not read; unverified), for brightness functions and projection bodies, as background.

The statement in this form and its proof are derived here.
