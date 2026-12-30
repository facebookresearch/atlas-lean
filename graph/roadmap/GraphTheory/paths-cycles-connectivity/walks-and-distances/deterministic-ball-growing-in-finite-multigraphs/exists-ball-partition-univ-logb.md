# Ball growing on all vertices with logarithmic radius

Let $V$ be a finite type with decidable equality and $E$ a finite type of edges, each edge $e$ with end points $\mathrm{end}_1(e), \mathrm{end}_2(e) \in V$; loops and parallel edges are allowed. For a set $B \subseteq V$, let $N_B(S)$ be the set of the vertices of $B$ joined by an edge to a vertex of $S$, and define $\mathrm{ball}_B(v, 0) = \{v\}$ and $\mathrm{ball}_B(v, r + 1) = \mathrm{ball}_B(v, r) \cup N_B(\mathrm{ball}_B(v, r))$.

For every real number $\varepsilon > 0$, the vertex set $V$ is the union of a finite family of pairwise disjoint sets $B$ such that each $B$ contains a vertex $v$ with $\mathrm{ball}_B(v, r) = B$ for some $r \le \lfloor \log_{1 + \varepsilon} |E| \rfloor + 1$, and at most $\varepsilon |E|$ edges have their two end points in no common set $B$. Here $\lfloor \cdot \rfloor$ is the floor of a real number truncated at $0$, and $\log_{1 + \varepsilon} 0 = 0$.

## Sources

- B. Awerbuch, *Complexity of network synchronization*, 1985.
- N. Linial and M. Saks, *Low diameter graph decompositions*, 1993.
