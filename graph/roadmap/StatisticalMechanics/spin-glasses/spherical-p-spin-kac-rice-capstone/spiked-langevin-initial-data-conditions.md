# Regularity and correlation conditions on initial data for spiked spherical Langevin dynamics

Ben Arous, Gheissari and Jagannath's recovery guarantees hold for initial data under which the pure-noise dynamics keeps the correlation drift on its typical scale $N^{-1/2}$ (Condition 1) and the initial first coordinate is bounded away from $0$ (Condition 2).

**Definition (Ben Arous–Gheissari–Jagannath).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), let $\beta \in (0, \infty) \cup \{\infty\}$ and let $\mu_N$, $N \ge 1$, be random probability measures on $\mathcal S^N$. For $\delta > 0$, $n \ge 1$ and $T > 0$ let

$$E^\beta_{n,\delta,N} = \bigcap_{\ell = 0}^{n-1} \bigl\{x : \bigl|L_{0,\beta}^\ell m_N(x)\bigr| \le N^{-1/2 + \delta}\bigr\}, \qquad \tilde E^\beta_{T,\delta,N} = \Bigl\{x : \sup_{t \le T} \bigl|e^{tL_{0,\beta}} L_{0,\beta} m_N(x)\bigr| \le N^{-1/2 + \delta}\Bigr\}.$$

1. $(\mu_N)$ *satisfies Condition 1 at level $n$* for $\beta$ if $\lim_{N\to\infty} \mu_N\bigl((E^\beta_{n,\delta,N})^c\bigr) = 0$ $\mathbb P$-almost surely, for every $\delta > 0$.
2. $(\mu_N)$ *weakly satisfies Condition 1 at level $\infty$* for $\beta$ if $\lim_{N\to\infty} \mu_N\bigl((\tilde E^\beta_{T,\delta,N})^c\bigr) = 0$ $\mathbb P$-almost surely, for every $\delta, T > 0$.
3. $(\mu_N)$ *satisfies Condition 2* if $\lim_{\varepsilon \to 0} \limsup_{N\to\infty} \mu_N(x_1 < \varepsilon) = 0$ $\mathbb P$-almost surely.
4. $(\mu_N)$ *satisfies Condition 2'* if $\lim_{N\to\infty} \mu_N(x_1 \le N^{-\delta}) = 0$ in probability, for every $\delta > 0$.

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)

## Remarks

The source's claims beyond the statement above. "The set $\tilde E_{T,\delta,N}$ is then the set of initializations for which the pure noise dynamics does not have an atypically strong push in the (opposite) direction of the spike before time $T$." "Clearly, $E_{\infty,\delta,N}$ is contained in $\tilde E_{T,\delta',N}$ for every $\delta' > \delta$, hence the qualifier 'weak'. The implication in the other direction does not obviously hold due to possible cancellations." "We emphasize that neither of these conditions involve the parameters $k$ (the non-linearity of the signal) or $\lambda$ (the signal-to-noise ratio)." (§2.2).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.2, Definitions 2.2 and 2.3.
