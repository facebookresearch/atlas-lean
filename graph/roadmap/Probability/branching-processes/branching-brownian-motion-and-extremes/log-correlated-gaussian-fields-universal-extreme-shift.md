# Logarithmic correction and randomly shifted Gumbel limit for the 2D discrete Gaussian free field

The maximum of the two-dimensional discrete Gaussian free field has second-order term $-\frac{3}{4}\sqrt{g}\,\ln \ln N$ and converges to a randomly shifted Gumbel law driven by critical Gaussian multiplicative chaos; Ding–Roy–Zeitouni (2017) prove convergence of the centered maximum for log-correlated Gaussian fields whose covariances converge in a suitable sense.

Let $(\eta_v)_{v \in V_N}$ be the zero-boundary discrete Gaussian free field on the square box $V_N = \{0, 1, \dots, N\}^2 \subset \mathbb{Z}^2$ normalized so that $\operatorname{Var}(\eta_v) = g \ln N + O(1)$ in the bulk (specifically $g = 2 / \pi$ when the covariance is the Green function of simple random walk on $\mathbb{Z}^2$, whereas under the unit-conductance discrete Laplacian $D - A$ the variance coefficient is $g = 1 / (2\pi)$, and $g = 1$ under logarithmic covariance $\ln_+ \frac{N}{|u - v| + 1} + O(1)$). Define the centering sequence

$$
m_N = 2\sqrt{g}\,\ln N - \frac{3}{4}\sqrt{g}\,\ln \ln N \qquad (N \ge 3)
$$

(giving $m_N = 2\sqrt{2/\pi}\,\ln N - \frac{3}{4}\sqrt{2/\pi}\,\ln \ln N$ for $g = 2/\pi$, and $m_N = 2\ln N - \frac{3}{4}\ln \ln N$ for $g = 1$, matching the $-\frac{3}{2}$ versus $-\frac{1}{2}$ i.i.d. ratio in the effective scale $t = 2 \ln N$). By the convergence theorems of Bramson–Ding–Zeitouni (2016), Ding–Roy–Zeitouni (2017), and the critical-chaos identification of Biskup–Louidor (2016, 2018), there exists a positive constant $C > 0$ such that for every $x \in \mathbb{R}$,

$$
\lim_{N \to \infty} \mathbb{P}\!\left(\max_{v \in V_N} \eta_v - m_N \le x\right) = \mathbb{E}\!\left[\exp\!\left(-C Z_{\mathrm{GFF}}\,e^{-(2 / \sqrt{g})\,x}\right)\right],
$$

where $Z_{\mathrm{GFF}} \in (0, \infty)$ is the total mass of the critical (derivative) Gaussian multiplicative chaos measure on $[0, 1]^2$.

## Depends on

- [Lalley–Sellke derivative martingale convergence and randomly shifted Gumbel limit](lalley-sellke-randomly-shifted-gumbel-limit.md)
- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../../random-fields/gaussian-free-field/discrete-gaussian-free-field.md)
- [Log-correlated Gaussian field](../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)

## Proof depends on

- [Bramson's logarithmic shift for the maximum of branching Brownian motion](bramson-logarithmic-shift-of-bbm-maximum.md)
- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../../random-fields/gaussian-free-field/discrete-gaussian-free-field.md)
- [Log-correlated Gaussian field](../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)

## Expansion

Add pages, each with its source, for: multiscale Gaussian comparison between the 2D discrete Gaussian free field and the modified branching random walk; the right-tail asymptotic of $\max_{v \in V_N} \eta_v - m_N$ via the Gibbs–Markov property; existence and positivity of the critical derivative Gaussian multiplicative chaos total mass $Z_{\mathrm{GFF}}$; and convergence of the centered maximum to the randomly shifted Gumbel law.

## Sources

- M. Bramson, J. Ding, and O. Zeitouni, *Convergence in law of the maximum of the two-dimensional discrete Gaussian free field*, Comm. Pure Appl. Math. 69(1) (2016), 62–119, Theorem 1.1, [Wiley](https://doi.org/10.1002/cpa.21621).
- J. Ding, R. Roy, and O. Zeitouni, *Convergence of the centered maximum of log-correlated Gaussian fields*, Ann. Probab. 45(6A) (2017), 3886–3928, Theorem 1.1, [Project Euclid](https://doi.org/10.1214/16-AOP1152).
- M. Biskup and O. Louidor, *Extreme local extrema of two-dimensional discrete Gaussian free field*, Comm. Math. Phys. 345 (2016), 271–304, [Springer](https://doi.org/10.1007/s00220-016-2619-6).
- M. Biskup and O. Louidor, *Full extremal process, cluster law and freezing for the two-dimensional discrete Gaussian free field*, Adv. Math. 330 (2018), 589–687, [DOI](https://doi.org/10.1016/j.aim.2018.02.018).
