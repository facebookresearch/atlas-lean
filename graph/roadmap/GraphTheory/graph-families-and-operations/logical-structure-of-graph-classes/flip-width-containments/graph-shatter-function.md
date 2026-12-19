# Shatter function of a graph

Let $G$ be a [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md). For each integer $n\ge 0$, its **shatter function** is

$$
\pi_G(n)=
\max_{X\subseteq V(G), |X|\le n}
\left|
\left\lbrace N_G(v)\cap X : v\in V(G)\right\rbrace
\right|,
$$

where $N_G(v)$ is the set of vertices adjacent to $v$ in $G$.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)

## Proof depends on

None.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, §7, definition immediately preceding Theorem 7.1.
