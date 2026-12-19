# Stretched-exponential hitting times from the Gibbs start below the threshold (k − 2)/2

For $k > 2$, $\beta < \infty$ and $\lambda = N^\alpha$ with $\alpha < (k-2)/2$, Langevin dynamics for the spiked spherical Hamiltonian started from the pure-noise Gibbs measure on the upper hemisphere needs stretched-exponential time to reach correlation $2N^{-1/2 + \varepsilon}$, except with stretched-exponentially small probability, $\mathbb P$-almost surely.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.10).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), fix $\xi$, $\beta \in (0, \infty)$ and an integer $k > 2$, and let $\lambda_N = N^\alpha$. Let $\pi_{0,\beta}$ be the probability measure on $\mathcal S^N$ with $d\pi_{0,\beta}(x) \propto \exp(-\beta H_0(x))\, dx$, let $\pi^+_{0,\beta} = \pi_{0,\beta}(\,\cdot \mid x_1 > 0)$, and for $\varepsilon > 0$ let $\tau_\varepsilon = \inf\{t > 0 : m_N(X_t) \ge \varepsilon\}$. If $\alpha < (k-2)/2$, there is a $c > 0$ such that for every sufficiently small $\varepsilon > 0$,

$$\limsup_{N\to\infty} \frac{1}{N^{2\varepsilon}} \log \int Q_x\Bigl(\tau_{2N^{-1/2+\varepsilon}} \le e^{cN^\varepsilon}\Bigr)\, d\pi^+_{0,\beta}(x) < -c \qquad \mathbb P\text{-almost surely}.$$

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)

## Expansion

Break into, following §7 of the source: (1) the definition of an $\varepsilon$-free energy well of height $h$ for a function $f$ under the Gibbs measure $\pi$ of a Hamiltonian $V_N$ (Definition 7.2, also Definition 2.12); (2) the exit-time lower bound from a free energy well, started from $\pi$ conditioned on $f^{-1}([a, b])$ (Theorem 7.4); (3) the equatorial spin-glass free-energy estimate $F_0(A_{\delta_N/2}) - F_0(A_{\delta_N} \setminus A_{\delta_N/2}) \ge CN^{-1+2\varepsilon}$ for $\delta_N = N^{-1/2+\varepsilon}$ (Lemma 7.5); (4) the free energy well of $f(x) = (x, e_1)$ for the Gibbs measure of $H$ when $\alpha < (k-2)/2$ (Proposition 7.1), and the comparison of $\pi_\beta$ and $\pi_{0,\beta}$ on the equatorial band that concludes the proof.

## Remarks

The source's claims beyond the statement above. "For the refutation problem, the threshold $\alpha_c(\infty)$ also has a natural (heuristic) interpretation: if $\alpha<\alpha_c(\infty)$, then Langevin dynamics started uniformly at random would take exponential time to solve the recovery problem when given a pure signal, i.e., $H_0(x)=0$. We conjecture that this is also the case when $H_0$ is added back, so that $\alpha_c(\infty)$ is sharp for uniform at random initialization." (§1). "Motivated by the fact that in the limit as $\beta \to 0$, $\pi^+_{0,\beta}$ approximates the volume measure on $\mathcal S^N \cap \{x_1 > 0\}$, we believe that a similar refutation result also holds for initialization from the volume measure whenever $\alpha < \alpha_c(\infty)$; this would make the thresholds $\alpha_c(\infty)$ and $k_c(\infty)$ sharp for initialization from the volume measure." (§2.4).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.4, Theorem 2.10, with the outline in §2.5.2 and the proof in §7.
