# Convergence of the bootstrap particle filter

Consider the state-space model

$$v_{j+1} = \Psi(v_j) + \xi_j, \quad \xi_j \sim N(0, \Sigma) \text{ i.i.d.}, \qquad y_{j+1} = h(v_{j+1}) + \eta_{j+1}, \quad \eta_j \sim N(0, \Gamma) \text{ i.i.d.},$$

on $\mathbb{R}^d$, with continuous $\Psi : \mathbb{R}^d \to \mathbb{R}^d$ and $h : \mathbb{R}^d \to \mathbb{R}^k$. Let $v_0 \sim \pi_0 = N(m_0, C_0)$. Assume $v_0$ and the two noise sequences are mutually independent, and $C_0$, $\Sigma$ and $\Gamma$ are positive definite. Fix an observed record $y_1, \dots, y_J$. Let $\pi_j$ be the filtering distribution, the conditional law of $v_j$ given $y_1, \dots, y_j$. By the [Bayesian filtering equations](../../bayesian-statistics/bayesian-filtering-equations.md), $\pi_{j+1} = \mathcal{A}_j \mathcal{P} \pi_j$, where the *prediction* operator applies the Markov kernel of the dynamics,

$$(\mathcal{P}\pi)(dv) = \int p(u, dv)\, \pi(du), \qquad p(u, \cdot) = N(\Psi(u), \Sigma),$$

and the *analysis* operator reweights by the likelihood $\ell_j(v) = \exp\bigl(-\tfrac12 |\Gamma^{-1/2}(y_{j+1} - h(v))|^2\bigr)$, $(\mathcal{A}_j \pi)(dv) = \ell_j(v)\,\pi(dv) / \int \ell_j\, d\pi$.

For an integer $N \ge 1$, the *bootstrap particle filter* sets $\pi^N_0 = \pi_0$ and, for $j = 0, \dots, J-1$: draw $v^{(n)}_j \sim \pi^N_j$ i.i.d. for $n = 1, \dots, N$; propagate $\hat v^{(n)}_{j+1} = \Psi(v^{(n)}_j) + \xi^{(n)}_j$ with fresh i.i.d. $\xi^{(n)}_j \sim N(0, \Sigma)$; and set

$$\pi^N_{j+1} = \sum_{n=1}^N w^{(n)}_{j+1}\, \delta_{\hat v^{(n)}_{j+1}}, \qquad w^{(n)}_{j+1} = \frac{\ell_j(\hat v^{(n)}_{j+1})}{\sum_{m=1}^N \ell_j(\hat v^{(m)}_{j+1})}.$$

So $\pi^N_{j+1} = \mathcal{A}_j S^N \mathcal{P} \pi^N_j$, where $S^N$ replaces a law by the empirical measure of $N$ independent samples from it. The $\pi^N_j$ are random probability measures; measure the distance between random probability measures $\mu, \nu$ by

$$d(\mu, \nu) = \sup_{|f|_\infty \le 1} \Bigl(\mathbb{E}\bigl[(\mu(f) - \nu(f))^2\bigr]\Bigr)^{1/2},$$

the supremum over measurable $f : \mathbb{R}^d \to \mathbb{R}$ with $\sup |f| \le 1$, the expectation over the sampling randomness.

**Theorem.** Suppose there is $\kappa \in (0, 1)$ with $\kappa \le \ell_j(v) \le \kappa^{-1}$ for all $v \in \mathbb{R}^d$ and $j = 0, \dots, J-1$. Then there is $c = c(J, \kappa)$, independent of $N$, such that

$$d(\pi_j, \pi^N_j) \le \frac{c}{\sqrt N} \qquad (j = 1, \dots, J).$$

Since $\ell_j$ is defined only up to a constant factor, the hypothesis is a bound on the ratio $\sup \ell_j / \inf \ell_j$.

**Proof.** The proof follows the pattern "consistency plus stability gives convergence". Consistency: $d(\mu, S^N \mu) \le N^{-1/2}$ for every law $\mu$, since $\mathbb{E}[(S^N\mu(f) - \mu(f))^2] = \operatorname{Var}_\mu(f)/N \le 1/N$. Stability: $d(\mathcal{P}\mu, \mathcal{P}\nu) \le d(\mu, \nu)$, because $\mathcal{P}\mu(f) = \mu(\mathcal{P}f)$ with $|\mathcal{P} f|_\infty \le 1$; and $d(\mathcal{A}_j \mu, \mathcal{A}_j \nu) \le (2/\kappa^2)\, d(\mu, \nu)$ from the bounds on $\ell_j$. With $e_j = d(\pi_j, \pi^N_j)$ and the triangle inequality,

$$e_{j+1} \le \frac{2}{\kappa^2}\Bigl(e_j + \frac{1}{\sqrt N}\Bigr), \qquad e_0 = 0,$$

and induction gives the bound with $c = \sum_{i=1}^{J} (2/\kappa^2)^i$.

The constant grows exponentially in $J$ in this argument. For linear $\Psi$ and $h$ the filtering distributions are Gaussian and are computed exactly by the [Kalman filter](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/README.md).

## Depends on

- [Bayesian filtering equations](../../bayesian-statistics/bayesian-filtering-equations.md)
- [Empirical measure of a sample](../../large-deviations/sanov-s-theorem/sample-empirical-measure.md), for the sampling operator $S^N$.

## Proof depends on

- [Bayesian filtering equations](../../bayesian-statistics/bayesian-filtering-equations.md)
- [Variance of the sample mean of i.i.d. samples](../../laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md), for the Monte Carlo consistency bound $\operatorname{Var}(S^N\mu(f)) = \operatorname{Var}_\mu(f)/N$: given the law $\mu$ being sampled, $S^N\mu(f)$ is the mean of $N$ i.i.d. copies of $f$ under $\mu$, square integrable because $|f|_\infty \le 1$.

## Sources

- D. Sanz-Alonso, A. M. Stuart and A. Taeb, *Inverse Problems and Data Assimilation*, lecture notes, arXiv:1810.06191v5 (14 February 2023), <https://arxiv.org/abs/1810.06191v5>: §7.1 (the independent-noise model and the standing continuity and positive-definiteness hypotheses in Assumption 7.1); §11.1 (The Setting: the model, the operators $\mathcal{P}$ (11.1) and $\mathcal{A}_j$), §11.2 (The Bootstrap Particle Filter, the operator $S^N$ and Algorithm 11.1), §11.3 (Bootstrap Particle Filter Convergence): the metric $d$, Lemma 11.2 (consistency), Lemma 11.3 (stability of $\mathcal{P}$), Assumption 11.4, Lemma 11.5 (stability of $\mathcal{A}_j$, constant $2/\kappa^2$) and Theorem 11.6 (convergence of the BPF) with its proof; Chapter 5, Theorem 5.2 (Monte Carlo error).
