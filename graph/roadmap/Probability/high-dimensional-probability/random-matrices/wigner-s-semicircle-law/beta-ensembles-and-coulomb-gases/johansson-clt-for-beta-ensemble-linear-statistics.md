# Johansson central limit theorem for linear statistics of beta-ensembles

For a one-dimensional $\beta$-ensemble in the one-cut regular regime, centered smooth linear spectral statistics $\sum_{i=1}^N f(\lambda_i) - N \int f\, d\mu_V$ converge without $N^{-1/2}$ normalization to a Gaussian limit with explicit $H^{1/2}$ variance proportional to $1/\beta$ and an explicit $(2/\beta - 1)$ mean shift.

Let $\mathbb{P}_{N,\beta,V}$ be a one-dimensional $\beta$-ensemble ($\beta > 0$) with a real-analytic (or sufficiently smooth, e.g. polynomial of even degree with positive leading coefficient) one-cut regular confining potential $V$ whose equilibrium measure $\mu_V$ has support $[a, b]$ ($a < b$) and density $\rho_V(x) = \frac{1}{2\pi} h(x)\sqrt{(b - x)(x - a)}$ with $h > 0$ on $[a, b]$. Let $f : \mathbb{R} \to \mathbb{R}$ be a $C^k$ test function ($k \ge 4$, compactly supported or bounded with bounded derivatives), and define its Chebyshev cosine coefficients on $[a, b]$ by

$$
c_m := \frac{2}{\pi} \int_0^\pi f\!\left(\frac{a + b}{2} + \frac{b - a}{2} \cos\theta\right) \cos(m\theta)\, d\theta, \qquad m \ge 1.
$$

Then as $N \to \infty$, the unnormalized linear spectral fluctuation $X_N(f) := \sum_{i=1}^N f(\lambda_i) - N \int_a^b f(x)\, d\mu_V(x)$ converges in distribution to a real Gaussian random variable $\mathcal{N}\bigl(m_{\beta, V}(f),\; \sigma_\beta^2(f)\bigr)$ whose variance depends on $V$ only through $[a, b]$ and equals

$$
\sigma_\beta^2(f) = \frac{1}{2\beta} \sum_{m=1}^\infty m\, c_m^2 = \frac{1}{2\pi^2 \beta} \int_{-1}^1 \int_{-1}^1 \left(\frac{\tilde{f}(u) - \tilde{f}(v)}{u - v}\right)^2 \frac{1 - uv}{\sqrt{1 - u^2}\sqrt{1 - v^2}}\, du\, dv,
$$

where $\tilde{f}(u) := f\bigl(\frac{a+b}{2} + \frac{b-a}{2} u\bigr)$, and whose asymptotic mean is

$$
m_{\beta, V}(f) = \left(\frac{2}{\beta} - 1\right) \left[\frac{f(a) + f(b)}{4} - \frac{1}{2\pi} \int_a^b \frac{f(x)}{\sqrt{(b - x)(x - a)}}\, dx - \frac{1}{2\pi^2} \int_a^b \frac{f(x)}{\sqrt{(b - x)(x - a)}} \left(\mathrm{p.v.} \int_a^b \frac{h'(y)}{h(y)} \frac{\sqrt{(b - y)(y - a)}}{y - x}\, dy\right) dx\right].
$$

In particular, for $\beta = 2$ the asymptotic mean vanishes ($m_{2, V}(f) = 0$), and for the Gaussian $\beta$-ensemble ($V(x) = x^2/2$, $[a, b] = [-2, 2]$, $h \equiv 1$) the $h'/h$ integral vanishes identically.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)

## Proof depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)
- [Ben Arous–Guionnet large deviation principle](../../../../large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md)

## Sources

- K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Math. J. 91 (1998), no. 1, 151–204, [DOI](https://doi.org/10.1215/S0012-7094-98-09108-6), Section 2, Theorem 2.4.
- P. Bourgade, K. Mody, and M. Pain, *Optimal local law and central limit theorem for $\beta$-ensembles*, Comm. Math. Phys. 390 (2022), no. 3, 1017–1079, [DOI](https://doi.org/10.1007/s00220-022-04311-2), Section 1, Theorem 1.2 (for general $C^k$ regularity and mesoscopic scales).
- G. Borot and A. Guionnet, *Asymptotic expansion of $\beta$ matrix models in the one-cut regime*, Comm. Math. Phys. 317 (2013), no. 2, 447–483, [DOI](https://doi.org/10.1007/s00220-012-1619-4), Section 4.
