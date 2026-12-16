# Curie–Weiss susceptibility divergence and critical non-Gaussian fluctuations

For $0 < \beta < 1$, the Curie–Weiss magnetization obeys a Gaussian central limit theorem $\sqrt{N}\,m_N \Rightarrow \mathcal{N}(0, (1-\beta)^{-1})$ with susceptibility exponent $\gamma = 1$, whereas at $\beta = 1$, $N^{1/4} m_N$ converges to a non-Gaussian quartic law.

Let $\mu_{\beta,N}$ be the zero-field Curie–Weiss Gibbs measure on $\{-1, +1\}^N$ at inverse temperature $\beta > 0$, with empirical magnetization $m_N(\sigma) = N^{-1} \sum_{i=1}^N \sigma_i$.

**Theorem (Ellis–Newman, 1978; Ellis–Newman–Rosen, 1980).**

1. (Subcritical Gaussian fluctuations and Curie–Weiss law, $0 < \beta < 1$.) Under $\mu_{\beta,N}$, as $N \to \infty$,

$$
\sqrt{N}\, m_N \xrightarrow{d} \mathcal{N}\Big(0,\, \frac{1}{1 - \beta}\Big),
$$

with uniform integrability of $N m_N^2$ yielding convergence of the zero-field magnetic susceptibility to the Curie–Weiss law (mean-field critical exponent $\gamma = 1$):

$$
\chi(\beta) := \lim_{N \to \infty} N\, \mathbb{E}_{\beta,N}[m_N^2] = \frac{1}{1 - \beta}.
$$

2. (Critical non-Gaussian fluctuations, $\beta = 1$.) At the critical point $\beta = 1$, the quadratic term in $\Psi_1(y) = \log\cosh(y) - \frac{y^2}{2} = -\frac{y^4}{12} + O(y^6)$ vanishes, the variance diverges at scale $N^{1/2}$, and under $\mu_{1,N}$,

$$
N^{1/4}\, m_N \xrightarrow{d} \frac{\exp(-x^4 / 12)\, dx}{\int_{-\infty}^{\infty} \exp(-u^4 / 12)\, du}.
$$

3. (Supercritical bimodal concentration, $\beta > 1$.) For $\beta > 1$, the law of $m_N$ under $\mu_{\beta,N}$ converges weakly to the symmetric mixture $\frac{1}{2}\delta_{+m^*(\beta)} + \frac{1}{2}\delta_{-m^*(\beta)}$, and conditioned on $m_N > 0$ (respectively $m_N < 0$), the rescaled fluctuation $\sqrt{N}(m_N - m^*(\beta))$ (respectively $\sqrt{N}(m_N + m^*(\beta))$) converges in distribution to a centered Gaussian with variance $(1 - m^*(\beta)^2) / (1 - \beta(1 - m^*(\beta)^2))$.

## Depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): Curie–Weiss Gibbs measure $\mu_{\beta,N}$ and empirical magnetization $m_N$
- [Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model](curie-weiss-hubbard-stratonovich-representation.md): Hubbard–Stratonovich representation of the Curie–Weiss Gibbs law
- [Curie–Weiss mean-field equation m = tanh(beta m) and pitchfork bifurcation](curie-weiss-self-consistency-and-bifurcation.md): uniqueness of $m = 0$ for $\beta \le 1$ and $\pm m^*(\beta)$ for $\beta > 1$

## Proof depends on

- [Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model](curie-weiss-hubbard-stratonovich-representation.md): exact auxiliary Gaussian variable coupling $m_N$ to $\exp(N \Psi_\beta(y))$ and Laplace asymptotics
- [Curie–Weiss mean-field equation m = tanh(beta m) and pitchfork bifurcation](curie-weiss-self-consistency-and-bifurcation.md): location of the global maximizers $0$ and $\pm m^*(\beta)$

## Sources

- R. S. Ellis and C. M. Newman, "Limit theorems for sums of dependent random variables occurring in statistical mechanics", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 44 (1978), 117–139, [doi:10.1007/BF00533049](https://doi.org/10.1007/BF00533049).
- R. S. Ellis, C. M. Newman, and J. S. Rosen, "Limit theorems for sums of dependent random variables occurring in statistical mechanics. II. Conditioning, multiple phases, and metastability", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 51 (1980), 153–169, [doi:10.1007/BF00536186](https://doi.org/10.1007/BF00536186).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter V, §V.9, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
