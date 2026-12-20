# Crossing pairs of vertex bipartitions

Let $V$ be a set of vertices. Subsets $S, T \subseteq V$ represent the unordered bipartitions $\{S, V \setminus S\}$ and $\{T, V \setminus T\}$. **Crossing data** on $V$ consist of a relation "$S$ and $T$ *cross*" on subsets of $V$ and a predicate "*crossing-free*" on families of subsets of $V$ such that:

- $S$ and $T$ cross if and only if all four *corners*

    $$
    S \cap T, \quad S \setminus T, \quad T \setminus S, \quad V \setminus (S \cup T)
    $$

    are nonempty;
- a family of subsets is crossing-free if and only if no two of its members cross.

## Related topics

- [The crossing data of a finite vertex set](crossing-bipartitions-2.md): two subsets $S$ and $T$ of a finite vertex set $V$ cross exactly when $S \cap T$, $S \setminus T$, $T \setminus S$ and $V \setminus (S \cup T)$ are all nonempty, and a family is crossing-free when no two members cross.
- [The weight $w(A, B)$ of the edges joining two disjoint vertex sets](weight-between.md) in an edge-weighted graph.

## Sources

- Efim A. Dinits, Alexander V. Karzanov, Michael V. Lomonosov, "On the Structure of a System of Minimum Edge Cuts of a Graph", Studies in Discrete Optimization (1976). The source works with the vertex set of a finite graph; crossing data on an arbitrary set are defined here.
