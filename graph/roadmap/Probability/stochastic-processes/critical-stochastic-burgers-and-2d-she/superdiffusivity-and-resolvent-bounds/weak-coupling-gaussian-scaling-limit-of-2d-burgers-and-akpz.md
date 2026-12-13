# Weak-coupling Gaussian scaling limits for 2D AKPZ and 2D stochastic Burgers

Under logarithmic weak-coupling scaling $\lambda_\varepsilon = \hat{\lambda} (\log \varepsilon^{-1})^{-1/2}$ on $\mathbb{T}^2$, both critical 2D AKPZ and critical 2D conservative stochastic Burgers converge to renormalized linear Gaussian SPDEs with exact closed-form effective diffusivities.

Let $T > 0$ and rescale space-time diffusively on the unit 2D torus $\mathbb{T}^2$ with Fourier UV cutoff at scale $\varepsilon^{-1}$ and weak coupling $\lambda_\varepsilon = \hat{\lambda} (\log \varepsilon^{-1})^{-1/2}$ ($\hat{\lambda} > 0$).

**Theorem (Weak-coupling Gaussian scaling limits in $d = 2$).**

1. *(2D AKPZ, Cannizzaro–Erhard–Toninelli 2023.)* As $\varepsilon \downarrow 0$, the stationary weakly coupled 2D AKPZ height field $h^\varepsilon$ converges in law in $C([0, T], \mathcal{D}'(\mathbb{T}^2))$ to the unique stationary Gaussian solution of the renormalized linear stochastic heat equation

$$
\partial_t h = \frac{\nu_{\mathrm{eff}}}{2}\, \Delta h + \sqrt{\nu_{\mathrm{eff}}}\, \xi, \qquad \nu_{\mathrm{eff}} := \sqrt{1 + \frac{2 \hat{\lambda}^2}{\pi}},
$$

and the bulk diffusivity converges to $\nu_{\mathrm{eff}}$.
2. *(2D conservative SBE, Cannizzaro–Gubinelli–Toninelli 2024.)* For $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$ (absorbing the weak-coupling constant into $\mathfrak{w}$), as $\varepsilon \downarrow 0$ the stationary weakly coupled 2D SBE $\eta^\varepsilon$ converges in law in $C([0, T], \mathcal{S}'(\mathbb{T}^2))$ to the unique stationary Gaussian solution of the anisotropic linear stochastic heat equation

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

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Expansion

Decompose the weak-coupling Gaussian scaling limits for 2D AKPZ and 2D SBE into four sub-steps:
1. **Weak-coupling replacement lemma:** show that under $\lambda_\varepsilon = \hat{\lambda}(\log \varepsilon^{-1})^{-1/2}$, off-diagonal operator errors vanish as $o(1)$ rather than merely staying bounded, converting the operator inequalities into sharp asymptotic equalities (CET Duke 2023, Section 4; CGT CMP 2024, Section 4).
2. **Closed-form fixed-point ODE for the effective multiplier:** solve the resulting 1D fixed-point ODEs in the logarithmic scale variable to derive $\nu_{\mathrm{eff}} = \sqrt{1 + 2\hat{\lambda}^2/\pi}$ for 2D AKPZ and $D_{\mathrm{SHE}} = |\mathfrak{w}|^{-2}[(\frac{3|\mathfrak{w}|^2}{2\pi} + 1)^{2/3} - 1]$ for 2D SBE (CET Duke 2023, Section 3; CGT CMP 2024, Section 3).
3. **Martingale problem convergence via approximate resolvent solutions:** construct finite-chaos approximate solutions to the Kolmogorov backward equation $(\mu - \mathcal{L}^\varepsilon) \varphi^\varepsilon = F$ and control the remainder via the Itô trick (CGT CMP 2024, Section 5).
4. **Tightness and identification of the stationary Gaussian limit:** establish tightness in $C([0, T], \mathcal{S}'(\mathbb{T}^2))$ and uniquely identify the limiting linear martingale problem.

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *Weak coupling limit of the Anisotropic KPZ equation*, Duke Math. J. 172 (2023), 3013–3104, Theorem 1.1 and Theorem 1.2, [Project Euclid](https://doi.org/10.1215/00127094-2022-0094).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Theorem 1.3, [Springer](https://doi.org/10.1007/s00220-024-04966-z).
