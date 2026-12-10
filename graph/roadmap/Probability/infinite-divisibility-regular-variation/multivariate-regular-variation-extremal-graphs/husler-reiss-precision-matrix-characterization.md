# Precision-matrix characterization of Hüsler–Reiss extremal graphical models

In a Hüsler–Reiss multivariate Pareto model with variogram $\Gamma$, extremal conditional independence $Y_i \perp_e Y_j \mid Y_{V \setminus \{i,j\}}$ holds if and only if the $(i, j)$ entry of the Hüsler–Reiss precision matrix $\Theta$ vanishes.

Let $d \ge 2$, $V = \{1, \dots, d\}$, and let $Y$ follow a Hüsler–Reiss multivariate Pareto distribution with strictly conditionally negative definite variogram matrix $\Gamma \in [0, \infty)^{d \times d}$. For each $k \in V$, let $\Sigma^{(k)} \in \mathbb{R}^{(d-1) \times (d-1)}$ be the positive definite log-ratio covariance matrix and $\Theta^{(k)} = (\Sigma^{(k)})^{-1}$. Define the symmetric positive semidefinite **Hüsler–Reiss precision matrix** $\Theta \in \mathbb{R}^{d \times d}$ as the Moore–Penrose pseudoinverse

$$
\Theta = P\!\left(-\frac{1}{2} P \Gamma P\right)^+ P, \qquad P = I_d - \frac{1}{d} \mathbf{1}\mathbf{1}^\top.
$$

Then $\Theta$ has rank $d - 1$ with kernel $\operatorname{span}(\mathbf{1})$, and for every $k \in V$ the principal submatrix obtained by deleting row and column $k$ satisfies $\Theta_{V \setminus \{k\}, V \setminus \{k\}} = \Theta^{(k)}$ (so $\Theta_{ik} = -\sum_{j \in V \setminus \{k\}} \Theta^{(k)}_{ij}$ for all $i \ne k$).

Consequently, for any two distinct vertices $i, j \in V$, the following statements are equivalent:

1. $Y_i \perp_e Y_j \mid Y_{V \setminus \{i, j\}}$;
2. $\Theta_{ij} = 0$;
3. for every $k \in V \setminus \{i, j\}$, $\Theta^{(k)}_{ij} = 0$, and for $k = j$, $\sum_{r \in V \setminus \{j\}} \Theta^{(j)}_{ir} = 0$.

In particular, a Hüsler–Reiss distribution is an extremal graphical model on a connected graph $G = (V, E)$ if and only if $\Theta_{ij} = 0$ for all non-edges $(i, j) \notin E$, directly paralleling precision-matrix sparsity in Gaussian graphical models.

## Depends on

- [Hüsler–Reiss multivariate Pareto distribution](husler-reiss-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Conditional independence in a Gaussian graphical model via the precision matrix](../../linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Proof depends on

- [Hüsler–Reiss multivariate Pareto distribution](husler-reiss-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Conditional independence in a Gaussian graphical model via the precision matrix](../../linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 4.3, Proposition 3.
- F. Röttger, S. Engelke, and P. Zwiernik, *Total positivity in multivariate extremes*, Annals of Statistics 51 (2023), 962–1004, [DOI:10.1214/23-AOS2272](https://doi.org/10.1214/23-AOS2272), Section 2.3 (Proposition 2.2) and Section 2.4 (Example 3, Eq. 14).
