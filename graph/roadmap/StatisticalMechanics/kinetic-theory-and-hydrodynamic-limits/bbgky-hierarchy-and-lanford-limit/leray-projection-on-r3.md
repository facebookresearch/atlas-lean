# Leray projection on $\mathbb R^3$

The Leray projection $\mathbb P$ is the $L^2(\mathbb R^3;\mathbb R^3)$-orthogonal projection onto the closed subspace

$$
H=\{u\in L^2(\mathbb R^3;\mathbb R^3):\nabla_x\cdot u=0\}.
$$

In particular, $\mathbb P(\nabla_xp)=0$ for $p\in H^1(\mathbb R^3)$. Equivalently, after assigning any value to the multiplier at the single point $\xi=0$,

$$
\widehat{\mathbb Pu}(\xi)=\left(I-\frac{\xi\otimes\xi}{|\xi|^2}\right)\hat u(\xi).
$$

This formula also defines $\mathbb P$ on every tempered field whose Fourier transform is represented by a locally integrable function (an extension introduced here). This includes $L^1+L^2$ fields and their distributional derivatives, which are the only extensions used on the limit pages.

## Depends on

- [A complete subspace has an orthogonal projection](../../../Analysis/hilbert-spaces/of-complete-space.md): existence of the orthogonal projection after the divergence-free subspace is shown closed

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, §1.4.2, p. 94, for the $L^2$ definition and $\mathbb P(\nabla_xp)=0$, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
- T. Tao, "Finite time blowup for an averaged three-dimensional Navier–Stokes equation", *Journal of the American Mathematical Society* 29 (2016), 601–674, §1, p. 2 of [arXiv:1402.0290v3](https://arxiv.org/abs/1402.0290v3), for the Fourier-multiplier formula on $L^2(\mathbb R^3;\mathbb R^3)$, [doi:10.1090/jams/838](https://doi.org/10.1090/jams/838).
