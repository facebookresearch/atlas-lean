# Min-UnCut instances on explicit simple graphs

A Min-UnCut instance is a finite simple unweighted graph given by a Boolean adjacency table, together with a positive integer threshold; its optimum is the least number of edges that can be left uncut by a labelling of the vertices.

**Instances.** An *instance* is a triple $(n, A, k)$ of a natural number $n$, the vertex count, which may be $0$; a table $A : \{0, \dots, n-1\}^2 \to \{0, 1\}$ with $A(u, v) = A(v, u)$ for all $u, v$ and $A(u, u) = 0$ for all $u$; and an integer $k \ge 1$. The table is that of the finite simple unweighted graph $G$ on $\{0, \dots, n-1\}$ whose edges are the unordered pairs $\{u, v\}$ with $A(u, v) = 1$.

**Uncut edges and optimum.** For a labelling $\lambda : \{0, \dots, n-1\} \to \{0, 1\}$, the number of *uncut* edges is

$$
u(\lambda) = \#\{(u, v) : u < v,\ A(u, v) = 1,\ \lambda(u) = \lambda(v)\},
$$

so that each unordered edge is counted once. The optimum is $u(G) = \min_\lambda u(\lambda)$ over all $2^n$ labellings, including the two constant labellings (which leave every edge uncut), and the empty labelling when $n = 0$. The threshold $k$ takes no part in $u(G)$; it is the value against which $u(G)$ is compared in gap statements.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the structure `MinUncut.Output` and the functions `Output.uncut` and `Output.opt` in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L60-L83).
