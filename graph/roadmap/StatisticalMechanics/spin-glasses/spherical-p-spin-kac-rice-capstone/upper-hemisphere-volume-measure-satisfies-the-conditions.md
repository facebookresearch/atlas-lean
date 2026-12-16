# The upper-hemisphere volume measure satisfies the conditions on initial data

The normalized volume measure on the upper hemisphere $\{x_1 > 0\}$ of $\mathcal S^N$ weakly satisfies Condition 1 at level $\infty$ at every inverse temperature and satisfies Condition 2.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.7).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), let $\mu_N$ be the normalized volume measure on $\mathcal S^N \cap \{x_1 > 0\}$. Then $(\mu_N)$ weakly satisfies Condition 1 at level $\infty$ for every $\beta \in (0, \infty) \cup \{\infty\}$ and satisfies Condition 2 ([conditions on initial data](spiked-langevin-initial-data-conditions.md)).

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)
- [Regularity and correlation conditions on initial data for spiked spherical Langevin dynamics](spiked-langevin-initial-data-conditions.md)

## Expansion

Break into, following §6.1 of the source: (1) the Poincaré lemma, concentration and anti-concentration of $m_N$ under the volume measure (Lemma 6.1), which give Condition 2; (2) the estimate $\mathrm{vol}^+\bigl(\sup_{t \le T} |e^{tL_{0,\beta}} L_{0,\beta} m_N(X)| \ge N^{-1/2 + \delta}\bigr) \le C e^{-N^\delta/C}$ eventually $\mathbb P$-almost surely (Theorem 6.2), proved in the rest of §6.1 (Lemmas 6.3 and 6.5) from the rotational invariance of the volume measure, which gives the weak Condition 1 at level $\infty$.

## Remarks

The source's claims beyond the statement above. "Though it should be the case that any reasonable initialization that is independent of $H_0$ and the direction $e_1$ weakly satisfies Condition 1 at level $\infty$, our proof relies in an essential way on the rotational invariance of the uniform measure on $\mathcal S^N$." (§6.1).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.3, Theorem 2.7, and its proof in §6.1.
