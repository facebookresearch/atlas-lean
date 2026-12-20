# Heterogeneous non-i.i.d. multi-site federated estimation model

A heterogeneous federated multi-site statistical model consists of $M$ decentralized sites with distinct local data distributions $P_1, \dots, P_M$, a weighted global objective $F(w) = \sum_{m=1}^M p_m F_m(w)$, quantitative inter-site gradient dissimilarity parameters, and partial site participation per round.

Let $M \ge 1$ be the number of sites (clients or clinical centers), with positive mixture weights $p_1, \dots, p_M > 0$ summing to $\sum_{m=1}^M p_m = 1$ (typically $p_m = 1/M$ or $p_m = n_m / N$ where $N = \sum_{m=1}^M n_m$). Each site $m \in \{1, \dots, M\}$ holds private samples drawn independently from a site-specific distribution $P_m$ (allowing non-i.i.d. covariate shift, label shift, or site-specific nuisance parameters) and defines a differentiable local objective $F_m : \mathbb{R}^d \to \mathbb{R}$ with stochastic gradient oracle $g_m(w; \xi)$ satisfying $\mathbb{E}[g_m(w; \xi)] = \nabla F_m(w)$ and bounded variance $\mathbb{E}[\|g_m(w; \xi) - \nabla F_m(w)\|_2^2] \le \sigma^2$.

The **global federated objective** is

$$
F(w) = \sum_{m=1}^M p_m F_m(w), \qquad w \in \mathbb{R}^d.
$$

Inter-site statistical heterogeneity is quantified by **$(G, B)$-bounded gradient dissimilarity**: there exist constants $G \ge 0$ and $B \ge 1$ such that for all $w \in \mathbb{R}^d$,

$$
\sum_{m=1}^M p_m \|\nabla F_m(w)\|_2^2 \le G^2 + B^2 \|\nabla F(w)\|_2^2
$$

(with $G = 0, B = 1$ in the homogeneous case $F_m \equiv F$). In **partial participation** with cohort size $S \in \{1, \dots, M\}$, at each communication round $r$ the server selects a random subset $\mathcal{S}_r \subseteq \{1, \dots, M\}$ of size $|\mathcal{S}_r| = S$ uniformly without replacement to perform local updates and transmit summaries without sharing raw site records.

## Depends on

- [Independence of sigma-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Independence of sigma-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- H. B. McMahan, E. Moore, D. Ramage, S. Hampson, and B. Agüera y Arcas, *Communication-efficient learning of deep networks from decentralized data*, Proceedings of the 20th International Conference on Artificial Intelligence and Statistics (AISTATS 2017), PMLR 54 (2017), 1273–1282, [PMLR](https://proceedings.mlr.press/v54/mcmahan17a.html), Section 1 and Section 2.
- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 2 and Section 3.
