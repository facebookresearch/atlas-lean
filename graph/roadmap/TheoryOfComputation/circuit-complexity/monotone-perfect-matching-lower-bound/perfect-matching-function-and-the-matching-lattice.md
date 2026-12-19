# The perfect matching function, the matching lattice and the random test graphs

Let $m \ge 1$ and let $K_{m,m}$ be the complete bipartite graph with parts $U = \{u_1, \dots, u_m\}$ and $V = \{v_1, \dots, v_m\}$. An input is a set $E \subseteq U \times V$ of edges, one Boolean variable $x_{i,j}$ for each edge $(u_i, v_j)$.

- **Perfect matching function.** $f_m(E) = 1$ iff $E$ contains a perfect matching, a set of $m$ vertex-disjoint edges; equivalently

    $$f_m = \bigvee_{\sigma \in S_m} \bigwedge_{i=1}^m x_{i, \sigma(i)},$$

    the logical permanent of the adjacency matrix of $E$, with $S_m$ the $m!$ permutations of $1, \dots, m$. It is a monotone Boolean function of $m^2$ variables.
- **Matching lattice.** For integers $s \ge 1$ and $r \ge 2$, let $\mathrm{Per}_s = \{E \subseteq K_{m,m} : E \text{ is a matching and } |E| \le s\}$ and let $\mathfrak M_m$ be the [lattice of $r$-closed subfamilies](r-closed-families-and-their-lattice.md) of the ambient family $\mathcal P = \mathrm{Per}_s$. Each member of $\mathfrak M_m$ is the family $\ulcorner \mathcal A \urcorner$ of all graphs containing a matching of an $r$-closed collection $\mathcal A \subseteq \mathrm{Per}_s$; its minimal members are matchings of at most $s$ edges.
- **Random test graphs.** $\mathrm{E}_+$ is a uniformly random perfect matching, each of the $m!$ perfect matchings with probability $1/m!$, so $\Pr[f_m(\mathrm{E}_+) = 1] = 1$. For a random two-colouring $h$ of the vertices of $K_{m,m}$, giving each vertex the value $0$ or $1$ independently with probability $\tfrac12$, $\mathrm{E}_- = \{(u, v) : h(u) = h(v)\}$.

## Depends on

- [$r$-closed families of an ambient family and their lattice](r-closed-families-and-their-lattice.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11, pp. 276–277.
