# Bulk diffusivity of 2D AKPZ as the variance of the integrated nonlinearity

The Green–Kubo bulk diffusivity $D_N$ of the stationary 2D AKPZ equation on the torus of side $2\pi N$ satisfies $t\, D_N(t) = t + N^2\, \mathbb{E}\big[B^N_{e_0}(t/N^2)^2\big]$, where $B^N_{e_0}$ is the time integral of the nonlinearity of the diffusively rescaled equation, tested against the constant Fourier mode.

Let $\lambda > 0$ and let $N \ge 1$ be an integer. Let $H_N$ be the [regularized 2D AKPZ process](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md), stationary modulo constants, on $\mathbb{T}^2_N$, the torus of side $2\pi N$, started from the Gaussian free field, and let $D_N(t)$, $t > 0$, be its [Green–Kubo bulk diffusivity](bulk-diffusivity-and-green-kubo-resolvent-representation.md),

$$
D_N(t) = 1 + \frac{2\lambda^2}{t} \int_0^t \int_0^s \int_{\mathbb{T}^2_N} \mathbb{E}\big[\tilde{\mathcal{N}}[H_N](r, x)\, \tilde{\mathcal{N}}[H_N](0, 0)\big]\, dx\, dr\, ds, \qquad \tilde{\mathcal{N}}[H] = \Pi_1\big((\Pi_1 \partial_1 H)^2 - (\Pi_1 \partial_2 H)^2\big).
$$

Let $h^N$ be the solution on $\mathbb{T}^2 = \mathbb{T}^2_1$ of

$$
\partial_t h^N = \tfrac12 \Delta h^N + \lambda\, \tilde{\mathcal{N}}^N(h^N) + \xi, \qquad \tilde{\mathcal{N}}^N(h) = \Pi_N\big((\Pi_N \partial_1 h)^2 - (\Pi_N \partial_2 h)^2\big),
$$

started from a Gaussian free field on $\mathbb{T}^2$, where $\Pi_M$ keeps the Fourier modes $|k| \le M$ and $\xi$ is a space-time white noise; then $H_N(t, x) = h^N(t/N^2, x/N)$ in law. The solution is stationary modulo constants only: its nonzero Fourier modes form a stationary process, while the spatial mean, driven by the zero mode of the full noise $\xi$ and of the nonlinearity, is not stationary. The nonlinearity does not see the mean. Its zero mode is kept in the tested current below. Let $e_0 \equiv \frac{1}{2\pi}$, the constant Fourier basis element of $L^2(\mathbb{T}^2)$, and $B^N_{e_0}(t) = \int_0^t \lambda\, \big\langle \tilde{\mathcal{N}}^N(h^N(s)), e_0 \big\rangle_{L^2(\mathbb{T}^2)}\, ds$.

**Lemma (Cannizzaro–Erhard–Toninelli, Lemma 4.1).** For all integers $N \ge 1$ and $t > 0$,

$$
t\, D_N(t) = t + N^2\, \mathbb{E}\Big[B^N_{e_0}\big(t/N^2\big)^2\Big],
$$

the expectation being under the process started from the Gaussian free field, whose nonzero modes are stationary.

## Depends on

- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)
- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)

## Proof depends on

- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)
- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, [Wiley](https://doi.org/10.1002/cpa.22108). Locators use the numbering and pages of arXiv:2007.12203v3: the equation (1.3)–(1.5) (p. 5), the bulk diffusivity (1.6) (p. 6), the rescaling (2.1)–(2.2) (p. 12), the time integral (3.1) (p. 15), Lemma 4.1 with (4.1) (p. 37) and its proof (p. 38).
