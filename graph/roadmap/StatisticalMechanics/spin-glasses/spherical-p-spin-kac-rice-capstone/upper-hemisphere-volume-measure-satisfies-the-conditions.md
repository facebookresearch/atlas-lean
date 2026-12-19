# The upper-hemisphere volume measure satisfies the conditions on initial data

The normalized volume measure on the upper hemisphere $\{x_1 > 0\}$ of $\mathcal S^N$ weakly satisfies Condition 1 at level $\infty$ at every inverse temperature and satisfies Condition 2.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.7).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), let $\mu_N$ be the normalized volume measure on $\mathcal S^N \cap \{x_1 > 0\}$. Then $(\mu_N)$ weakly satisfies Condition 1 at level $\infty$ for every $\beta \in (0, \infty) \cup \{\infty\}$ and satisfies Condition 2 ([conditions on initial data](spiked-langevin-initial-data-conditions.md)).

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)
- [Regularity and correlation conditions on initial data for spiked spherical Langevin dynamics](spiked-langevin-initial-data-conditions.md)

## Expansion

Break into, following §6.1 of the source: (1) the Poincaré lemma, concentration and anti-concentration of $m_N$ under the volume measure (Lemma 6.1), which give Condition 2; (2) the estimate $\mathrm{vol}^+\bigl(\sup_{t \le T} |e^{tL_{0,\beta}} L_{0,\beta} m_N(X)| \ge N^{-1/2 + \delta}\bigr) \le C e^{-N^\delta/C}$ eventually $\mathbb P$-almost surely (Theorem 6.2), proved in the rest of §6.1 (Lemmas 6.3 and 6.5) from the rotational invariance of the volume measure, which gives the weak Condition 1 at level $\infty$.

- Prove that if $X$ is drawn from the normalized volume measure on $\mathcal S^N$, then $\sqrt N\,m_N(X)$ converges in distribution to a standard Gaussian random variable as $N\to\infty$ (used without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Lemma 6.1, citing Vershynin, 2018).
- Prove that there is a universal constant $C>0$ such that the normalized volume measure of $\{x\in\mathcal S^N:|m_N(x)|>t\}$ is at most $Ce^{-t^2N/C}$ for every $t>0$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Lemma 6.1).
- Prove that there are $c,\Lambda>0$ such that, with $\mathbb P$-probability $1-O(e^{-cN})$, the operator norm of the spherical Hessian $\nabla^2H_0(x)$ is less than $\Lambda$ for every $x\in\mathcal S^N$ (used without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, proof of Lemma 6.3, citing Ben Arous, Gheissari and Jagannath, 2018).
- Prove that, for the gradient descent $\hat Y_t$ for $H_0$, there are $c,\Lambda>0$ such that with $\mathbb P$-probability $1-O(e^{-cN})$, $|\nabla H_0(\hat Y_t)|\ge|\nabla H_0(\hat Y_0)|e^{-\Lambda t}$ for every $\hat Y_0$ and every $t>0$, and that if $\hat Y_0$ is drawn from the normalized volume measure, then with probability $1-O(e^{-cN})$, for every $C>0$, $|\nabla H_0(\hat Y_t)|\ge c\sqrt Ne^{-\Lambda t}$ for all $t>0$ and $\inf_{t\le\frac C\Lambda\log N}|\nabla H_0(\hat Y_t)|\ge cN^{-C+1/2}$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Lemma 6.3 and its proof).
- Prove that for every $\beta\in(0,\infty)$ and $T>0$ there is $c>0$ such that, for the Langevin dynamics $\hat X_t$ for $H_0$ at inverse temperature $\beta$ started from the normalized volume measure, $\inf_{t\in[0,T]}|\nabla H_0(\hat X_t)|\ge c\sqrt N$ outside an event of probability $O(e^{-cN})$ (used without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Remark 6.4, citing Ben Arous, Gheissari and Jagannath, 2018).
- Prove that if the gradient descent $\hat Y_t$ for $H_0$, or the Langevin dynamics $\hat X_t$ for $H_0$, starts from the normalized volume measure, then for every $t\ge0$ both the position divided by $\sqrt N$ and the unit vector $\nabla H_0/|\nabla H_0|$ at time $t$ are uniformly distributed on the unit sphere of $\mathbb R^N$, under the joint law of the start, $H_0$ and the dynamics (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Lemma 6.5 and its proof).
- Prove that for every $\beta\in(0,\infty)\cup\{\infty\}$ and $T>0$ there is $C>0$ such that for every $\delta>0$, eventually $\mathbb P$-almost surely, the normalized volume measure on $\mathcal S^N\cap\{x_1>0\}$ gives the set $\{x:\sup_{t\le T}|e^{tL_{0,\beta}}L_{0,\beta}m_N(x)|\ge N^{-1/2+\delta}\}$ measure at most $Ce^{-N^\delta/C}$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Theorem 6.2 and its proof).

## Remarks

The source's claims beyond the statement above. "Though it should be the case that any reasonable initialization that is independent of $H_0$ and the direction $e_1$ weakly satisfies Condition 1 at level $\infty$, our proof relies in an essential way on the rotational invariance of the uniform measure on $\mathcal S^N$." (§6.1).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.3, Theorem 2.7, and its proof in §6.1.
- arXiv:1808.00921v2 (2019), read; published as *The Annals of Probability* 48 (2020), 2052–2087.
