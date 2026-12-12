# Four-moment matching for a Gaussian-divisible entry

Any admissible pair of third and fourth moments is attained, up to an error $C\gamma$ in the fourth moment, by a random variable with a Gaussian component of size $\gamma$: this is what lets a comparison argument reach a given Wigner ensemble from one that has already been run along the Ornstein–Uhlenbeck flow.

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

The condition $m_4 - m_3^2 - 1 \ge 0$ is exactly what a mean-zero, variance-one variable must satisfy, by the Cauchy–Schwarz inequality applied to $\xi$ and $\xi^2 - 1$; so the lemma says that every admissible target is reached. The first three moments are matched exactly and the fourth only to $O(\gamma)$, which is the asymmetry the comparison theorems are written to tolerate. Applied entry by entry, it produces, for a given generalized Wigner matrix $\hat H$ with variance profile $\hat s_{ij}$ and a time $t$, an initial generalized Wigner matrix $H_0$ whose Ornstein–Uhlenbeck evolution $H_t = e^{-t/2}H_0 + (1 - e^{-t})^{1/2}U$ matches the first three moments of $\hat H$ exactly and its fourth moments to within $N^{-c}$. The Gaussian fraction is read off after normalizing each entry to unit variance: with $U$ of variance $N^{-1}$ per off-diagonal entry, the entry $(i,j)$ carries $\gamma_{ij} = (1 - e^{-t})/(N\hat s_{ij})$, and $H_0$ has the profile $s^0_{ij} = e^{t}(\hat s_{ij} - (1 - e^{-t})/N)$, which is again doubly stochastic and, for small $t$, again within the bounds a generalized Wigner matrix asks of it.

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Sources

- L. Erdős, H.-T. Yau and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, J. Comb. 2 (2011), no. 1, 15–81, [DOI](https://doi.org/10.4310/JOC.2011.v2.n1.a2), Section 3, Lemma 3.4.
- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 5, the proof of Theorem 1.2, where the lemma is used to choose the initial condition of the flow.
