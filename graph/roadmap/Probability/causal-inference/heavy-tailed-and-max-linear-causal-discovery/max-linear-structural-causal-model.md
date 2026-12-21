# Recursive max-linear structural causal model

A recursive max-linear structural causal model replaces additive structural equations on a DAG with max-times equations $X_i = \bigvee_{j \in \mathrm{pa}(i)} c_{ij} X_j \vee c_{ii} Z_i$, modeling extreme-shock propagation through a directed causal network.

Let $d \ge 1$, let $G = (V, E)$ be a finite directed acyclic graph on $V = \{1, \dots, d\}$, and let $Z = (Z_1, \dots, Z_d)^\top$ be a vector of mutually independent, strictly positive, atom-free random variables, each with support $(0, \infty)$ (in extreme-value applications, independent regularly varying innovations with common tail index $\alpha > 0$, such as unit Fréchet or $\mathrm{Pareto}(\alpha)$).

A random vector $X = (X_1, \dots, X_d)^\top$ in $(0, \infty)^d$ follows a **recursive max-linear structural causal model** (or **max-linear Bayesian network**) on $G$ with edge-weight matrix $C = (c_{ij})_{i,j \in V} \in [0, \infty)^{d \times d}$ if $c_{ij} > 0$ for every $(j \to i) \in E$, $c_{ij} = 0$ for $i \ne j$ with $(j \to i) \notin E$, $c_{ii} > 0$ for every $i \in V$, and

$$
X_i = \max\!\left(\max_{j \in \mathrm{pa}_G(i)} c_{ij} X_j,\; c_{ii} Z_i\right) = \bigvee_{j \in \mathrm{pa}_G(i)} (c_{ij} X_j) \vee (c_{ii} Z_i) \qquad \text{for every } i \in V,
$$

where the maximum over an empty parent set is taken as $0$.

Because $G$ is acyclic, the recursion determines $X$ uniquely by topological induction from source nodes to sinks. Writing $X$ in max-times algebraic notation yields the fixed-point equation $X = C_0 \odot X \vee D \odot Z$, where $(C_0)_{ij} = c_{ij}$ for $i \ne j$, $(C_0)_{ii} = 0$, $D = \operatorname{diag}(c_{11}, \dots, c_{dd})$, and $(A \odot v)_i = \bigvee_{j=1}^d A_{ij} v_j$.

## Depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multivariate regular variation and exponent measure](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/multivariate-regular-variation.md)

## Proof depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- N. Gissibl and C. Klüppelberg, *Max-linear models on directed acyclic graphs*, Bernoulli 24 (2018), 2693–2720, [DOI:10.3150/17-BEJ941](https://doi.org/10.3150/17-BEJ941), Section 1, Eq. (1.3).
- C. Améndola, C. Klüppelberg, S. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Section 2.
