# Corner structure of two crossing minimum cuts

Let $G$ be a finite undirected network on a vertex set $V$ with symmetric nonnegative weights $w(x, y) = w(y, x) \ge 0$, where, for distinct vertices, a positive weight means an edge and zero means no edge. Diagonal weights do not enter the cuts. For $X, Y \subseteq V$ write $w(X, Y) = \sum_{x \in X} \sum_{y \in Y} w(x, y)$, and call $w(X, V \setminus X)$ the [cut capacity](../../matchings-and-flows/max-flow-min-cut-theorem/cut-capacity.md) of $X$. Let $\lambda > 0$ be at most the cut capacity of every nonempty proper subset of $V$, and let $S, T \subseteq V$ both have cut capacity $\lambda$, so that $\lambda$ is the minimum cut capacity. Suppose $S$ and $T$ [cross](crossing-vertex-bipartitions.md): the corners $A = S \cap T$, $B = S \setminus T$, $C = T \setminus S$ and $D = V \setminus (S \cup T)$ are all nonempty. Then each of $A, B, C, D$ has cut capacity $\lambda$, there are no diagonal edges,

$$
w(A, D) = w(B, C) = 0,
$$

and each of the four cyclically adjacent pairs carries exactly half the minimum cut capacity:

$$
w(A, B) = w(B, D) = w(D, C) = w(C, A) = \lambda / 2 .
$$

## Sources

- Efim A. Dinits, Alexander V. Karzanov, Michael V. Lomonosov, "On the Structure of a System of Minimum Edge Cuts of a Graph", Studies in Discrete Optimization (1976).
- Hiroshi Nagamochi, Tiko Kameda, "Constructing Cactus Representation for All Minimum Cuts in an Undirected Network", Journal of the Operations Research Society of Japan 39(2) (1996), Lemmas 3.1 and 3.2, pp. 139–140, <https://doi.org/10.15807/jorsj.39.135>.
