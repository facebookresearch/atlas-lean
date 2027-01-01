# Strong path-of-sets system

**Definition (Chekuri–Chuzhoy, §3, p. 12).** Let $w$ and $\ell$ be positive integers. A path-of-sets system of width $w$ and length $\ell$ in a graph $G$ has the following data:

1. An ordered sequence $S_1,\ldots,S_\ell$ of pairwise disjoint vertex sets, each inducing a connected subgraph of $G$.
2. In each $S_i$, disjoint sets $A_i,B_i$ of $w$ vertices each. They are linked in $G[S_i]$: for every $A'\subseteq A_i$ and $B'\subseteq B_i$, there are $\min\{|A'|,|B'|\}$ pairwise vertex-disjoint paths from $A'$ to $B'$ inside $G[S_i]$.
3. For each $1\le i<\ell$, a family of $w$ paths from $B_i$ to $A_{i+1}$. Across all these families the paths are pairwise vertex-disjoint, and no internal vertex belongs to any $S_j$.

The system is **strong** if each of $A_i$ and $B_i$ is also node-well-linked in $G[S_i]$. The two sources test this differently.

- **Chekuri–Chuzhoy.** For any two subsets $U,W$ of the same terminal set with $|U|=|W|$, there are $|U|$ pairwise vertex-disjoint paths from $U$ to $W$ inside $G[S_i]$. The subsets may overlap, and a path may consist of a single vertex of $U\cap W$.
- **Chuzhoy–Tan.** Only disjoint subsets $U,W$ of the same terminal set are tested, and $\min\{|U|,|W|\}$ pairwise vertex-disjoint paths are required. This is strong in the sense of Chuzhoy and Tan. They use pairwise disjoint connected subgraphs as clusters, with linkedness and node-well-linkedness required within the specified subgraphs (§2, p. 5).

The first test implies the second, but not conversely. Take two cliques that share exactly two vertices $s,t$, a private vertex $u$ of the first and a private vertex $v$ of the second, and the terminal set $\{s,t,u,v\}$. Disjoint subsets can always be joined as required. But there are no three disjoint paths from $\{s,t,u\}$ to $\{s,t,v\}$: two of them start at $s$ and $t$, and the path from $u$ would have to leave the first clique through $s$ or $t$.

## Sources

- C. Chekuri and J. Chuzhoy, “Polynomial bounds for the grid-minor theorem,” *Journal of the ACM* 63(5):40:1–40:65, 2016, [DOI](https://doi.org/10.1145/2820609); arXiv:1305.6577v5, §3, definition of a path-of-sets system and its strong version, p. 12.
- J. Chuzhoy and Z. Tan, “Towards tight(er) bounds for the excluded grid theorem,” *Journal of Combinatorial Theory, Series B* 146:219–265, 2021, [DOI](https://doi.org/10.1016/j.jctb.2020.09.010); arXiv:1901.07944v1, §2, definitions of linkedness, node-well-linkedness, and a strong path-of-sets system, p. 5.
