# Separation of tuples in a flat graph

Let $G$ be a flat simple undirected graph with vertex set $V$, let $n\ge 1$ and
$m\ge 0$ be integers and let $A\subseteq V^n$ be infinite. There are an infinite
$B\subseteq A$ and a finite set $S\subseteq V$ such that for any two distinct
tuples $\bar a,\bar b\in B$,

$$
d_S(\bar a,\bar b)>m.
$$

This compares every coordinate of $\bar a$ with every coordinate of $\bar b$.
Distances are measured after deleting $S$, with value $+\infty$ if there is no
remaining path between the two vertices.

## Depends on

- [Flat graphs](flat-graph.md)
- [Distance between tuples after deleting a vertex set](distance-after-vertex-deletion.md)

## Proof depends on

- [Flatness and separation by finitely many vertices](flatness-and-finite-separators.md)

## Sources

- K.-P. Podewski and M. Ziegler, [*Stable graphs*](https://doi.org/10.4064/fm-100-2-101-107), Fundamenta Mathematicae 100 (1978), 101–107, Corollary 3, p. 104.
