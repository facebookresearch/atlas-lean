# Microscopic energy lower limit and the tagged-field Gibbs upper bound

Use the [Leblé–Serfaty confinement hypotheses](leble-serfaty-admissible-confinement.md). Write $I_V$ for the mean-field energy and $\zeta$ for the nonnegative effective confinement; let $H_N$ and $Z_{N,\beta}$ be the canonical Hamiltonian and partition function. For $N$ particles $X_N$, the microscopic energy $w_N(X_N,\mu_V)$ is the remainder in the splitting

$$
H_N(X_N)=N^2 I_V(\mu_V)+2N\sum_{i=1}^N\zeta(x_i)+
\begin{cases}
-\frac{N}{d}\log N+Nw_N(X_N,\mu_V),&\text{logarithmic},\\
N^{1+s/d}w_N(X_N,\mu_V),&\text{power-law}.
\end{cases}
$$

Write $\overline{\mathbb W}(\bar P,\mu_V)$ for the tagged renormalized energy from §2.7; in the nonlocal cases it uses the electric extension with weight $|y|^\gamma$ and normalization $1/c_{d,s}$. If $w_N(X_N,\mu_V)$ is bounded, a subsequence of tagged empirical fields $\overline{\operatorname{Emp}}_N(X_N)$ converges weakly to a stationary tagged law $\bar P$ with $\overline{\mathbb W}(\bar P,\mu_V)\le\liminf_N w_N(X_N,\mu_V)$.

Let $\bar{\mathfrak P}_{N,\beta}$ be the law of this tagged field for particles sampled from the canonical Gibbs law. Remove the macroscopic contribution from the partition function by setting

$$
K_{N,\beta}=Z_{N,\beta}\begin{cases}
\exp\!\left(\frac\beta2[N^2I_V(\mu_V)-\frac Nd\log N]\right),&\text{logarithmic},\\
\exp\!\left(\frac\beta2 N^{2-s/d}I_V(\mu_V)\right),&\text{power-law}.
\end{cases}
$$

For a stationary tagged target $\bar P$ with finite renormalized energy, put $F_\beta(\bar P)=\frac\beta2\overline{\mathbb W}(\bar P,\mu_V)+\overline{\operatorname{ent}}[\bar P\mid\Pi^1]$. For balls of the weak topology, the local upper bound is

$$
\limsup_{\delta\downarrow0}\limsup_{N\to\infty}\frac1N
\left(\log\bar{\mathfrak P}_{N,\beta}(B(\bar P,\delta))+\log K_{N,\beta}\right)
\le |\Sigma|-1-F_\beta(\bar P).
$$

## Depends on

- [Confinement hypotheses for the Leblé–Serfaty empirical-field principle](leble-serfaty-admissible-confinement.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Poisson and fixed-count bounds for tagged empirical fields](poisson-and-fixed-count-tagged-field-bounds.md)
- [Lower bounds and the support conditioning for the Leblé–Serfaty reference law](leble-serfaty-reference-field-large-deviations.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), equations (1.13)–(1.14) (p. 8), §§2.3, 2.5 and 2.7, Proposition 3.1 (p. 19), and §4.2, equations (4.6), (4.8), and (4.10) (pp. 25–26).
