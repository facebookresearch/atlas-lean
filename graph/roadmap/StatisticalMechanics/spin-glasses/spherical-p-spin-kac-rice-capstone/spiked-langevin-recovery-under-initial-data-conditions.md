# Order-one-time strong recovery under the conditions on initial data

For $k > 2$ and $\lambda = N^\alpha$, Langevin dynamics and gradient descent for the spiked spherical Hamiltonian reach correlation $1 - \varepsilon$ with the planted direction in order-one time, with probability tending to one, $\mathbb P$-almost surely, from any initial data satisfying Condition 2, as soon as $\alpha > (k-2)/2$ under the weak Condition 1 at level $\infty$, or $\alpha > \alpha_c(n)$ under Condition 1 at level $n$.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.4).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), fix $\xi$, $\beta \in (0, \infty) \cup \{\infty\}$ and an integer $k > 2$, let $\lambda = N^\alpha$, and let $\mu_N$ be random probability measures on $\mathcal S^N$ satisfying Condition 2 ([conditions on initial data](spiked-langevin-initial-data-conditions.md)). For $n \ge 1$ let

$$\alpha_c(n) = \frac{k-1}{2} - \frac{n-1}{2n}, \qquad \alpha_c(\infty) = \frac{k-2}{2}.$$

1. If $(\mu_N)$ weakly satisfies Condition 1 at level $\infty$ for $\beta$, then for every $\alpha > \alpha_c(\infty)$ and every $\varepsilon > 0$ there is a $T_0$ such that for every $T > T_0$,

    $$\lim_{N\to\infty} \int Q_x\Bigl(\min_{t \in [T_0, T]} m_N(X_t^\beta) \ge 1 - \varepsilon\Bigr)\, d\mu_N(x) = 1 \qquad \mathbb P\text{-almost surely}.$$

2. If $(\mu_N)$ satisfies Condition 1 at level $n$ for $\beta$, the same holds for every $\alpha > \alpha_c(n)$.

If $(\mu_N)$ satisfies Condition 2' instead of Condition 2, both convergences hold in probability.

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)
- [Regularity and correlation conditions on initial data for spiked spherical Langevin dynamics](spiked-langevin-initial-data-conditions.md)

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): the evolution $dm = \bigl(\beta\lambda k m^{k-1}(1 - m^2) + L_0 m\bigr)\, dt + dM_t^m$ of the correlation (2.14)
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): the high-probability bounds on the noise below

## Expansion

Break into, following §§3–5 of the source: (1) the $\mathcal G$-norm regularity of the noise, $\mathbb P(\|H_0\|_{\mathcal G^n} \ge KN + r) \lesssim \exp(-cr^2/N)$ (Theorem 3.3, from Theorem 3.3 of the 2018 preprint the source cites, G. Ben Arous, R. Gheissari and A. Jagannath, "Bounding flows for spherical spin glass dynamics", arXiv:1808.00929v1; it is Theorem 4.3 of arXiv:1808.00929v2, whose listing gives the journal reference *Communications in Mathematical Physics* 373 (2020), 1011–1048, [doi:10.1007/s00220-019-03649-4](https://doi.org/10.1007/s00220-019-03649-4)), with the same bounds for $\Delta H_0$ and $|\nabla H_0|^2$ (Corollary 3.6) and the ladder relations for the generators (Lemma 3.5); (2) weak recovery implies strong recovery when $\lambda_N \to \infty$ (Lemma 4.1), and order-one weak recovery from correlation $r_N$ with $\lambda_N r_N^{k-1} = \gamma \ge \gamma_0$ (Theorem 4.2 and Lemma 4.3); (3) the power-law comparison inequality for $f(t) \ge a + \int_0^t c f^\gamma(s)\, ds$ (Lemma 5.1) and the growth estimate for observables under perturbed Langevin generators (Theorem 5.3), which give the escape from correlation $N^{-1/2}$ to $C N^{-\alpha/(k-1)}$ in time $1$ (Theorem 5.5); (4) the modifications for gradient descent, $\beta = \infty$ (§5.4).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.2, Theorem 2.4, with the outline in §2.5.1 and the proof in §§3–5.
