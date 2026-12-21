# Critical and reachability *-separation Markov properties for max-linear Bayesian networks

In a recursive max-linear Bayesian network on a DAG $\mathcal{D}$ with weight matrix $C$, $*$-separation in the conditional reachability DAG $\mathcal{D}_K^*$ and in the critical DAG $\mathcal{D}_K^*(C)$ yields global Markov properties strictly stronger than classical $d$-separation.

Let $X = C^* \odot Z$ be a recursive max-linear Bayesian network on a finite DAG $\mathcal{D} = (V, E)$ with edge-weight matrix $C$ supported on $\mathcal{D}$ (normalized to $c_{ii} = 1$) and mutually independent positive atom-free innovations $Z_1, \dots, Z_d$ with support $(0, \infty)$. For a conditioning set $K \subseteq V$:

- the **conditional reachability DAG** $\mathcal{D}_K^*$ on $V$ has edge $j \to i$ if and only if there exists a directed path in $\mathcal{D}$ from $j$ to $i$ not factoring through $K$ (Definition 5.1);
- the **critical DAG** $\mathcal{D}_K^*(C)$ on $V$ has edge $j \to i$ if and only if $c_{ij}^* > 0$ and **no** critical (max-weighted) directed path from $j$ to $i$ factors through $K$ (Definition 5.2).

For disjoint subsets $I, J, K \subseteq V$, write $I \perp_{\mathcal{D}^*} J \mid K$ (respectively $I \perp_{C^*} J \mid K$) if there is no $*$-connecting path between $I$ and $J$ relative to $K$ in $\mathcal{D}_K^*$ (respectively in $\mathcal{D}_K^*(C)$), in the sense of Améndola et al. (2022), Definitions 5.4–5.6.

1. **Strict hierarchy of separation criteria (Corollary 5.9).** Every $d$-separation implies $\mathcal{D}^*$-separation, which implies $C^*$-separation:

$$
I \perp_{\mathcal{D}} J \mid K \;\Longrightarrow\; I \perp_{\mathcal{D}^*} J \mid K \;\Longrightarrow\; I \perp_{C^*} J \mid K.
$$

2. **Context-free global Markov property for fixed $C$ (Theorem 5.14).** For fixed coefficient matrix $C$ and all disjoint $I, J, K \subseteq V$,

$$
I \perp_{C^*} J \mid K \;\Longrightarrow\; X_I \perp X_J \mid X_K.
$$

3. **Weight-free global Markov property (Theorem 5.15).** For all disjoint $I, J, K \subseteq V$,

$$
I \perp_{\mathcal{D}^*} J \mid K \;\Longrightarrow\; X_I \perp X_J \mid X_K \qquad \text{for every } C \text{ supported on } \mathcal{D}.
$$

For example, on the four-node diamond $1 \to 2 \to 4$, $1 \to 3 \to 4$ with $K = \{2\}$ and critical path $1 \to 2 \to 4$ ($c_{42} c_{21} \ge c_{43} c_{31}$), the edge $1 \to 4$ is absent from $\mathcal{D}_{\{2\}}^*(C)$, so $1 \perp_{C^*} 4 \mid 2$ yields $X_1 \perp X_4 \mid X_2$ even though $1 \to 3 \to 4$ is $d$-connecting (Example 5.10).

## Depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Expansion

Break down into four results following Améndola, Klüppelberg, Lauritzen, and Tran (2022), Sections 3–6:

1. **Source DAG and context-specific conditional representation (Theorem 4.3 and Corollary 4.5):** for any possible context $\{X_K = x_K\}$, define the source DAG $\mathcal{C}(X_K = x_K)$ and prove the compact representation of $X_A \mid (X_K = x_K)$ in terms of bounded and equality-constrained innovations $Z$.
2. **Inclusion hierarchy of derived DAGs (Lemma 5.3 and Corollary 5.9):** prove $\mathcal{D}_K^* \supseteq \mathcal{D}_K^*(C) \supseteq \mathcal{C}(X_K = x_K)$ and deduce the separation chain $I \perp_{\mathcal{D}} J \mid K \implies I \perp_{\mathcal{D}^*} J \mid K \implies I \perp_{C^*} J \mid K \implies I \perp_{(C^*, x_K)} J \mid K$.
3. **Context-specific and context-free soundness (Theorems 5.12, 5.14, and 5.15):** prove $I \perp_* J \mid K$ in $\mathcal{C}(X_K = x_K) \implies X_I \perp X_J \mid (X_K = x_K)$ via Lemma 5.11 and lift via Lemma 5.3 to Theorems 5.14 and 5.15.
4. **Context-specific completeness (Theorem 6.2):** construct positive-probability conditional events witnessing $X_I \not\perp X_J \mid (X_K = x_K)$ for each of the five $*$-connecting path types in $\mathcal{C}(X_K = x_K)$.

## Sources

- C. Améndola, C. Klüppelberg, S. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Sections 4–6 (Definitions 5.1–5.6, Corollary 5.9, Example 5.10, Theorems 5.12, 5.14, 5.15, and 6.2).
