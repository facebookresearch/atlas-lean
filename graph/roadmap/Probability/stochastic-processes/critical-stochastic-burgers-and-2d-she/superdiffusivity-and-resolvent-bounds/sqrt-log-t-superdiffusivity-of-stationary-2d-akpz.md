# Strong-coupling $(\log t)^{1/2}$ superdiffusivity of the stationary 2D AKPZ equation

At fixed positive coupling $\lambda > 0$, the stationary 2D anisotropic KPZ equation is logarithmically superdiffusive: the lower and upper limits, as $N \to \infty$, of $\mathcal{D}_N(\mu) = \mu \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ scale as $\mu^{-1}\sqrt{L(\mu, 0)}$ with $L(\mu, 0) = 1 + \lambda^2 \log(1 + \mu^{-1})$ up to double-logarithmic factors $(\log L(\mu, 0))^{\pm(5 + \delta)}$.

Let $\lambda > 0$, let $Q = \operatorname{diag}(1, -1)$, and for each torus size $N \ge 1$ let $h_N$ be the [regularized 2D AKPZ process](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) on $\mathbb{T}^2_N$, started from the Gaussian free field and stationary modulo constants (its spatial mean is not stationary), with [Green–Kubo bulk diffusion coefficient](bulk-diffusivity-and-green-kubo-resolvent-representation.md) $D_N(t)$ and Laplace transform $\mathcal{D}_N(\mu) := \mu \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$). Set $L(\mu, 0) := 1 + \lambda^2 \log(1 + \mu^{-1})$.

**Theorem (Cannizzaro–Erhard–Toninelli $(\log t)^{1/2}$ superdiffusivity of 2D AKPZ).** For every $\delta > 0$, there exists a constant $c_\delta \in (0, \infty)$ (depending on $\lambda$ and $\delta$) such that for all sufficiently small $\mu > 0$,

$$
\frac{1}{c_\delta\, \mu} \sqrt{L(\mu, 0)}\, \bigl(\log L(\mu, 0)\bigr)^{-(5 + \delta)} \le \liminf_{N \to \infty} \mathcal{D}_N(\mu) \le \limsup_{N \to \infty} \mathcal{D}_N(\mu) \le \frac{c_\delta}{\mu} \sqrt{L(\mu, 0)}\, \bigl(\log L(\mu, 0)\bigr)^{5 + \delta}.
$$

## Depends on

- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Bulk diffusivity of 2D AKPZ as the variance of the integrated nonlinearity](bulk-diffusivity-as-variance-of-integrated-akpz-nonlinearity.md)
- [Laplace-transform bounds on the variance of the time-integrated AKPZ nonlinearity](laplace-bounds-on-variance-of-integrated-akpz-nonlinearity.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, [Wiley](https://doi.org/10.1002/cpa.22108). Locators use the numbering and pages of arXiv:2007.12203v3: the equation (1.3)–(1.5) (p. 5), the bulk diffusivity (1.6), its Laplace transform (1.7) and $L(x, 0)$ (p. 6), Theorem 1.1 with (1.8)–(1.9) (p. 7), and the proof of Theorem 1.1 from Lemma 4.1 and Proposition 3.13 in Section 4.1 (pp. 37–38).
