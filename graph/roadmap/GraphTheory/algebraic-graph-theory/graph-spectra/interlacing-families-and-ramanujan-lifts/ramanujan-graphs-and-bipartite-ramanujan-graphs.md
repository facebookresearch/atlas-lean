# Ramanujan graphs

A finite simple graph $G$ is *Ramanujan of degree $d$*, for a natural number $d$, if it is connected and $d$-regular and every eigenvalue $\lambda$ of its real adjacency matrix, counted with multiplicity, other than $d$ and $-d$ satisfies $|\lambda| \le 2\sqrt{d-1}$ (with $\sqrt{d - 1}$ read as $0$ when $d = 0$).

## Remarks

A $d$-regular bipartite graph is *bipartite Ramanujan* when every eigenvalue except the largest and the smallest, in decreasing order with multiplicity, has absolute value at most $2\sqrt{d-1}$: [Is Bipartite Ramanujan](../../../graph-families-and-operations/expansion-and-mixing/expander-graphs/is-bipartite-ramanujan.md). The [Alon-Boppana bound](../../../graph-families-and-operations/expansion-and-mixing/expander-graphs/alon-boppana.md) states that the spectral parameter of large $d$-regular graphs is at least $2\sqrt{d-1}/d - o(1)$. So for fixed $d \ge 3$ the threshold $2\sqrt{d-1}$ cannot be lowered for an infinite family of connected non-bipartite $d$-regular graphs whose number of vertices tends to infinity. For a bipartite graph the bound gives nothing here: the eigenvalue $-d$ already makes the spectral parameter $1$, and the definitions on this page leave that eigenvalue out.

## Sources

- Alexander Lubotzky, Ralph Phillips, Peter Sarnak, "Ramanujan graphs", Combinatorica 8(3) (1988).
- Adam W. Marcus, Daniel A. Spielman, Nikhil Srivastava, "Interlacing families I: bipartite Ramanujan graphs of all degrees", Annals of Mathematics 182(1) (2015); arXiv:1304.4132.
