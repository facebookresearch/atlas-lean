# Four-moment matching for a Gaussian-divisible entry

Any admissible pair of third and fourth moments is attained, up to an error $C\gamma$ in the fourth moment, by a real random variable with a Gaussian component of size $\gamma$.

Let $\xi^{\mathrm{G}}$ be a standard real Gaussian variable, and recall that a real random variable $\xi$ has **subexponential decay** when $\mathbb{P}(|\xi| > x) \le C \exp(-x^{c})$ for some $C, c > 0$ and all $x > 0$. Write $m_j(\xi) = \mathbb{E}[\xi^j]$.

**Lemma (Erdős–Yau–Yin, Lemma 3.4).** Let $C_2 > 0$ and let $m_3, m_4$ be real numbers with

$$
m_4 - m_3^2 - 1 \ge 0, \qquad m_4 \le C_2 .
$$

Then for every sufficiently small $\gamma > 0$, how small depending only on $C_2$, there is a real random variable $\xi_\gamma$ with subexponential decay, independent of $\xi^{\mathrm{G}}$, such that

$$
\xi' = (1-\gamma)^{1/2}\,\xi_\gamma + \gamma^{1/2}\,\xi^{\mathrm{G}}
$$

has $m_1(\xi') = 0$, $m_2(\xi') = 1$, $m_3(\xi') = m_3$ and $|m_4(\xi') - m_4| \le C\gamma$, with $C$ depending only on $C_2$.

The condition $m_4 - m_3^2 - 1 \ge 0$ is exactly what a mean-zero, variance-one variable must satisfy, by the Cauchy–Schwarz inequality applied to $\xi$ and $\xi^2 - 1$; so the lemma says that every admissible target is reached. The first three moments are matched exactly and the fourth only to $O(\gamma)$, which is the asymmetry the comparison theorems are written to tolerate.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Erdős, H.-T. Yau and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, J. Comb. 2 (2011), no. 1, 15–81, [DOI](https://doi.org/10.4310/JOC.2011.v2.n1.a2); read in the preprint [arXiv:1003.3813v7](https://arxiv.org/abs/1003.3813), whose numbering the locator uses: Section 3, Lemma 3.4.
- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 5, the proof of Theorem 1.2, where the lemma is used to choose the initial condition of the flow.
