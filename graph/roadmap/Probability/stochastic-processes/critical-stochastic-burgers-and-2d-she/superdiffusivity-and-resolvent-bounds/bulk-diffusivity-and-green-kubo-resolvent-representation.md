# Green–Kubo bulk diffusivity and Laplace-transform resolvent identity

For stationary 2D AKPZ and 2D SBE on the torus $\mathbb{T}^2_N$, the macroscopic bulk diffusivity $D_N(t)$ is defined by the space-time Green–Kubo integral of the nonlinear current autocorrelation, so its Laplace transform reduces directly to the zero-total-momentum second-chaos resolvent inner product.

Let $N \ge 1$, let $\mathcal{L}_N = \mathcal{L}_0 + \mathcal{A}$ be the generator of either the regularized 2D AKPZ or the regularized 2D SBE on $\mathbb{T}^2_N$ with stationary Gaussian law $\mu_N$, and let $\widetilde{\mathcal{N}}_N(r, x) \in \mathcal{H}_2$ denote the local quadratic nonlinear current field in the second Wiener chaos (specifically $\Pi_1(\langle \nabla \Pi_1 h_N, Q \nabla \Pi_1 h_N \rangle)(r, x)$ for 2D AKPZ and $:\!(\Pi_1 \eta_N)(r, x)^2\!:$ for 2D SBE).

The **bulk diffusion coefficient** $D_N(t)$ ($t > 0$) is defined by the Green–Kubo space-time formula

$$
D_N(t) := 1 + \frac{c_{\mathrm{mod}}}{t} \int_0^t \int_0^s \int_{\mathbb{T}^2_N} \mathbb{E}_{\mu_N}\!\bigl[\widetilde{\mathcal{N}}_N(r, x)\, \widetilde{\mathcal{N}}_N(0, 0)\bigr]\, dx\, dr\, ds,
$$

where $c_{\mathrm{mod}} = 2\lambda^2$ for 2D AKPZ (Cannizzaro–Erhard–Toninelli Eq. (1.6)) and $c_{\mathrm{mod}} > 0$ incorporates the $|\mathfrak{w}|$-dependent normalization for 2D SBE (Haunschmid-Sibitz Eq. (3.3)). Taking the Laplace transform $\widehat{D}_N(\mu) := \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$) — and in Cannizzaro–Erhard–Toninelli Eq. (1.7), $\mathcal{D}_N(\mu) := \mu \widehat{D}_N(\mu) = \mu \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ — yields the exact **resolvent representation**

$$
\widehat{D}_N(\mu) = \frac{1}{\mu^2} \left(1 + c_{\mathrm{mod}}\, \Bigl\langle \widetilde{\mathcal{N}}_N(0, 0),\, (\mu - \mathcal{L}_N)^{-1} \int_{\mathbb{T}^2_N} \widetilde{\mathcal{N}}_N(0, x)\, dx \Bigr\rangle_{\mu_N}\right),
$$

so the large-time anomalous growth of $D_N(t)$ as $t \to \infty$ is governed directly by the small-$\mu$ divergence of this zero-total-momentum second-chaos resolvent quadratic form.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 1, Eq. (1.6) and Section 3.1, [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Eq. (3.3), [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
