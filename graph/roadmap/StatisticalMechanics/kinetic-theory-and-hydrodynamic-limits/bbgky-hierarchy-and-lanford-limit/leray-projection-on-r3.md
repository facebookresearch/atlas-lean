# Leray projection on $\mathbb R^3$

The Leray projection $\mathbb P$ is the $L^2(\mathbb R^3;\mathbb R^3)$-orthogonal projection onto the closed subspace

$$
H=\{u\in L^2(\mathbb R^3;\mathbb R^3):\nabla_x\cdot u=0\}.
$$

Equivalently, on $L^2$ its Fourier multiplier is

$$
\widehat{\mathbb Pu}(\xi)
 =\left(I-\frac{\xi\otimes\xi}{|\xi|^2}\right)\widehat u(\xi)
$$

for almost every $\xi\ne0$; the value at $\xi=0$ is immaterial. In particular, $\mathbb P(\nabla_xp)=0$ for $p\in H^1(\mathbb R^3)$.

## Depends on

- [A complete subspace has an orthogonal projection](../../../Analysis/hilbert-spaces/of-complete-space.md): existence of the orthogonal projection after the divergence-free subspace is shown closed

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, §1.4.2, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
