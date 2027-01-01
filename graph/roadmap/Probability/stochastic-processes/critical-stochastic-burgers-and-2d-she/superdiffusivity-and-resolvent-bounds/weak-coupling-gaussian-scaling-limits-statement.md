# Weak-coupling Gaussian scaling limits for 2D AKPZ and 2D stochastic Burgers

Under logarithmic weak-coupling scaling $\lambda_\varepsilon = \hat{\lambda} (\log \varepsilon^{-1})^{-1/2}$ on $\mathbb{T}^2$, both critical 2D AKPZ and critical 2D conservative stochastic Burgers converge to renormalized linear Gaussian SPDEs with exact closed-form effective diffusivities.

Let $T > 0$ and rescale space-time diffusively on the unit 2D torus $\mathbb{T}^2$ with Fourier UV cutoff at scale $\varepsilon^{-1}$ and weak coupling $\lambda_\varepsilon = \hat{\lambda} (\log \varepsilon^{-1})^{-1/2}$ ($\hat{\lambda} > 0$).

**Theorem (Weak-coupling Gaussian scaling limits in $d = 2$).**

1. *(2D AKPZ, Cannizzaro–Erhard–Toninelli 2023.)* As $\varepsilon \downarrow 0$, the weakly coupled 2D AKPZ height field $h^\varepsilon$, started from a Gaussian free field, converges in law in $C([0, T], \mathcal{D}'(\mathbb{T}^2))$ to the Gaussian solution, started from the same free field and stationary only in its nonzero Fourier modes, of the renormalized linear stochastic heat equation

    $$
    \partial_t h = \frac{\nu_{\mathrm{eff}}}{2}\, \Delta h + \sqrt{\nu_{\mathrm{eff}}}\, \xi, \qquad \nu_{\mathrm{eff}} := \sqrt{1 + \frac{2 \hat{\lambda}^2}{\pi}},
    $$

and the bulk diffusivity converges to $\nu_{\mathrm{eff}}$.
2. *(2D conservative SBE, Cannizzaro–Gubinelli–Toninelli 2024.)* For $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$ and the coupling $\lambda_\varepsilon = (\log \varepsilon^{-2})^{-1/2}$, that is $\hat\lambda = 1/\sqrt 2$ (any other constant is absorbed into $\mathfrak{w}$), as $\varepsilon \downarrow 0$ the weakly coupled 2D SBE $\eta^\varepsilon$, started from its stationary law, the spatial white noise, converges in law in $C([0, T], \mathcal{S}'(\mathbb{T}^2))$ to the unique solution, started from the same stationary law, of the anisotropic linear stochastic heat equation

$$
\partial_t \eta = \frac{1}{2}\Bigl(\Delta + D_{\mathrm{SHE}}\, (\mathfrak{w}\cdot\nabla)^2\Bigr)\eta + \Bigl(-\Delta - D_{\mathrm{SHE}}\, (\mathfrak{w}\cdot\nabla)^2\Bigr)^{1/2} \xi,
$$

with explicit effective diffusivity

$$
D_{\mathrm{SHE}} = \frac{1}{|\mathfrak{w}|^2}\left[\left(\frac{3 |\mathfrak{w}|^2}{2\pi} + 1\right)^{2/3} - 1\right],
$$

preserving the spatial white-noise invariant measure.

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Weak-coupling Gaussian scaling limit of the 2D anisotropic KPZ equation](weak-coupling-limit-of-2d-akpz.md), the first assertion.
- [Weak-coupling Gaussian scaling limit of the conservative stochastic Burgers equation](weak-coupling-limit-of-conservative-stochastic-burgers.md), which states the second source's theorem in that source's own normalization.

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *Weak coupling limit of the Anisotropic KPZ equation*, Duke Math. J. 172 (2023), 3013–3104, Theorem 1.1 and Theorem 1.2, [Project Euclid](https://doi.org/10.1215/00127094-2022-0094).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Theorem 1.3, [Springer](https://doi.org/10.1007/s00220-024-04966-z).
