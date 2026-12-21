# Milman–Pajor equivalence between hyperplane slicing and the isotropic constant

For every isotropic convex body $K \subset \mathbb{R}^n$ and every unit direction $\theta$, the central hyperplane section volume $\mathrm{vol}_{n-1}(K \cap \theta^\perp)$ is universally comparable to $L_K^{-1}$.

There exist absolute positive constants $c_1, c_2 > 0$, independent of dimension $n \ge 1$, such that for every isotropic convex body $K \subset \mathbb{R}^n$ and every unit vector $\theta \in \mathbb{S}^{n-1}$,

$$\frac{c_1}{L_K} \le \mathrm{vol}_{n-1}(K \cap \theta^\perp) \le \frac{c_2}{L_K}.$$

Consequently, for any dimension $n \ge 1$, the minimal maximal-hyperplane-section volume over volume-$1$ convex bodies in $\mathbb{R}^n$ is comparable (up to universal constants) to $L_n^{-1}$. In particular, the hyperplane slicing problem holds with a universal constant $c > 0$ if and only if $\sup_{n \ge 1} L_n < \infty$.

The proof considers the one-dimensional marginal density $f_\theta(t) = \mathrm{vol}_{n-1}(K \cap (\theta^\perp + t\theta))$, which is log-concave on $\mathbb{R}$ by the Brunn–Minkowski inequality, has mean $0$ and variance $L_K^2$, and therefore satisfies $f_\theta(0) \asymp L_K^{-1}$ by Hensley's inequality for centered log-concave densities.

## Depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)
- [Hyperplanes in $\mathbb{R}^n$](../is-hyperplane.md)

## Proof depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)
- [Hyperplanes in $\mathbb{R}^n$](../is-hyperplane.md)

## Sources

- D. Hensley, *Slicing convex bodies—bounds for slice area in terms of the body's covariance*, Proc. Amer. Math. Soc. 79(4) (1980), 619–622, [DOI: 10.2307/2042510](https://doi.org/10.2307/2042510).
- V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball of a normed $n$-dimensional space*, Lecture Notes in Mathematics 1376, Springer (1989), 64–104, [DOI: 10.1007/bfb0090049](https://doi.org/10.1007/bfb0090049).
- S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex Bodies*, AMS Mathematical Surveys and Monographs 196 (2014), Ch. 3, [DOI: 10.1090/surv/196](https://doi.org/10.1090/surv/196).
