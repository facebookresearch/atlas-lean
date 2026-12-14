# Lott–Sturm–Villani curvature-dimension condition CD(K, N) and RCD(K, N)

A metric measure space $(X, d, \mathfrak{m})$ satisfies the Lott–Sturm–Villani synthetic Ricci curvature bound $\mathrm{CD}(K, N)$ if Boltzmann or Rényi entropies are appropriately convex along quadratic Wasserstein geodesics, and satisfies $\mathrm{RCD}(K, N)$ when additionally its Cheeger energy is quadratic (infinitesimal Hilbertianity).

Let $(X, d, \mathfrak{m})$ be a metric measure space with $\operatorname{supp}\mathfrak{m} = X$, let $K \in \mathbb{R}$, and let $N \in (1, \infty]$.

**Infinite-dimensional $\mathrm{CD}(K, \infty)$.** $(X, d, \mathfrak{m})$ satisfies $\mathrm{CD}(K, \infty)$ if for every $\mu_0, \mu_1 \in \mathcal{P}_2(X)$ with finite Boltzmann entropy, there exists a constant-speed $W_2$-geodesic $(\mu_t)_{t \in [0, 1]}$ joining $\mu_0$ to $\mu_1$ along which

$$\operatorname{Ent}_{\mathfrak{m}}(\mu_t) \le (1 - t)\operatorname{Ent}_{\mathfrak{m}}(\mu_0) + t\operatorname{Ent}_{\mathfrak{m}}(\mu_1) - \frac{K}{2} t(1 - t) W_2(\mu_0, \mu_1)^2 \qquad (t \in [0, 1]).$$

**Finite-dimensional $\mathrm{CD}(K, N)$, $N \in (1, \infty)$.** $(X, d, \mathfrak{m})$ satisfies $\mathrm{CD}(K, N)$ if for all boundedly supported $\mu_0 = \rho_0\mathfrak{m}$ and $\mu_1 = \rho_1\mathfrak{m}$ in $\mathcal{P}_2(X)$, there exist an optimal coupling $\pi \in \Pi(\mu_0, \mu_1)$ and a $W_2$-geodesic $(\mu_t)_{t \in [0, 1]}$ such that for all $N' \ge N$ and $t \in [0, 1]$,

$$\mathcal{S}_{N'}(\mu_t \mid \mathfrak{m}) \le -\int_{X \times X} \left[\tau_{K, N'}^{(1-t)}(d(x, y))\rho_0(x)^{-1/N'} + \tau_{K, N'}^{(t)}(d(x, y))\rho_1(y)^{-1/N'}\right] d\pi(x, y).$$

**Riemannian curvature-dimension condition $\mathrm{RCD}(K, N)$.** $(X, d, \mathfrak{m})$ satisfies $\mathrm{RCD}(K, N)$ if it satisfies $\mathrm{CD}(K, N)$ and its Cheeger energy is a quadratic form (infinitesimal Hilbertianity, introduced by Ambrosio–Gigli–Savaré for $N = \infty$ and developed in the finite-dimensional setting by Gigli and Erbar–Kuwada–Sturm). On smooth complete $n$-dimensional Riemannian manifolds $(M, d_g, dV_g)$, $\mathrm{CD}(K, N)$ and $\mathrm{RCD}(K, N)$ characterize $\operatorname{Ric}_g \ge K g$ and $n \le N$.

## Depends on

- [Metric measure space and quadratic Wasserstein geodesics](metric-measure-space-and-quadratic-wasserstein-space.md)
- [Boltzmann and Rényi entropies and Lott–Sturm–Villani distortion coefficients](renyi-entropy-and-distortion-coefficients.md)

## Proof depends on

- [Metric measure space and quadratic Wasserstein geodesics](metric-measure-space-and-quadratic-wasserstein-space.md)
- [Boltzmann and Rényi entropies and Lott–Sturm–Villani distortion coefficients](renyi-entropy-and-distortion-coefficients.md)

## Sources

- J. Lott and C. Villani, [*Ricci curvature for metric-measure spaces via optimal transport*](https://doi.org/10.4007/annals.2009.169.903), Ann. of Math. (2) 169 (2009), 903–991, Definitions 5.13 and 5.22.
- K.-T. Sturm, [*On the geometry of metric measure spaces. I & II*](https://doi.org/10.1007/s11511-006-0002-8), Acta Math. 196 (2006), 65–177, Definition 4.1 (I) and Definition 1.3 (II).
- L. Ambrosio, N. Gigli, and G. Savaré, [*Metric measure spaces with Riemannian Ricci curvature bounded from below*](https://doi.org/10.1215/00127094-2681605), Duke Math. J. 163 (2014), 1405–1490 ($N = \infty$).
- N. Gigli, [*On the differential structure of metric measure spaces and applications*](https://doi.org/10.1090/memo/1113), Mem. Amer. Math. Soc. 236 (2015), no. 1113 (finite $N$).
- M. Erbar, K. Kuwada, and K.-T. Sturm, [*On the equivalence of the entropic curvature-dimension condition and Bochner's inequality on metric measure spaces*](https://doi.org/10.1007/s00222-014-0563-7), Invent. Math. 201 (2015), 993–1071.
