# Minimum spanning tree recovery of extremal tree graphical models

For a tree-structured multivariate Pareto graphical model, the extremal variogram $\Gamma$ is an additive tree metric, so the underlying tree $T$ is the unique minimum spanning tree for $\Gamma$; under an additional strictness condition, the extremal correlations $\chi$ recover $T$ as well.

Let $T = (V, E)$ be a tree on $V = \{1, \dots, d\}$ ($d \ge 2$), and let $Y$ be a multivariate Pareto distribution that is an extremal graphical model on $T$ with continuous positive exponent measure density $\lambda$ on $(0, \infty)^d$ (the page assumes a continuous positive density $\lambda$; Engelke and Volgushev 2022 prove Propositions 4 and 5 without it). For every pair of distinct vertices $i, j \in V$, let $\mathrm{ph}(i, j) \subseteq E$ denote the edge set of the unique path between $i$ and $j$ in $T$.

1. **Extremal variogram additivity.** Assume $\operatorname{Var}(\log(Y^{(k)}_i / Y^{(k)}_j)) < \infty$ for all $i, j, k \in V$, and define the extremal variogram $\Gamma^{(k)}_{ij} = \operatorname{Var}(\log Y^{(k)}_i - \log Y^{(k)}_j)$ (which equals $\Gamma_{ij}$ independent of $k$ in the Hüsler–Reiss model) and the averaged variogram $\Gamma_{ij} = \frac{1}{d}\sum_{k=1}^d \Gamma^{(k)}_{ij}$. If $\Gamma_{e} > 0$ for every $e \in E$, then

$$
\Gamma_{ij} = \sum_{e \in \mathrm{ph}(i, j)} \Gamma_e \qquad \text{for all } i, j \in V,
$$

and $T$ is the **unique minimum spanning tree** of the complete weighted graph $(V, \Gamma)$:

$$
T = \arg\min_{T' \in \mathcal{T}(V)} \sum_{(i, j) \in E(T')} \Gamma_{ij}.
$$

2. **Extremal correlation characterization.** For all distinct $h, l \in V$ and every edge $(i, j) \in \mathrm{ph}(h, l)$, $\chi(Y_h, Y_l) \le \chi(Y_i, Y_j)$. If moreover this inequality is strict whenever $(i, j) \ne (h, l)$, then $T$ is the unique minimum spanning tree for the distances $\rho_{ij} = -\log \chi(Y_i, Y_j)$ (Engelke and Volgushev 2022, Section 4.1, Proposition 5).

## Depends on

- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Hüsler–Reiss multivariate Pareto distribution](husler-reiss-pareto-distribution.md)
- [Upper tail dependence coefficient and extremal correlation](tail-dependence-coefficient-and-extremal-correlation.md)

## Proof depends on

- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Extremal Hammersley–Clifford theorem on decomposable graphs](extremal-graphical-models-on-decomposable-graphs-factorize.md)
- [Precision-matrix characterization of Hüsler–Reiss extremal graphical models](husler-reiss-precision-matrix-characterization.md)

## Sources

- S. Engelke and S. Volgushev, *Structure learning for extremal tree models*, Journal of the Royal Statistical Society Series B 84 (2022), 2055–2087, [DOI:10.1111/rssb.12556](https://doi.org/10.1111/rssb.12556), Section 4.1, Proposition 4, Corollaries 1–2, and Proposition 5.
