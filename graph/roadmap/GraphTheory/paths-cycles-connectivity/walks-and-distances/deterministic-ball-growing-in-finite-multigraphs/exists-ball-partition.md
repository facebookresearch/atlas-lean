# Deterministic ball growing

Let $V$ be a type with decidable equality and $E$ a finite type of edges, each edge $e$ with end points $\mathrm{end}_1(e), \mathrm{end}_2(e) \in V$; loops and parallel edges are allowed. An edge is an inner edge of a set $S \subseteq V$ if both its end points lie in $S$. For a finite set $U \subseteq V$, let $N_U(S)$ be the set of the vertices of $U$ joined by an edge to a vertex of $S$, and define the ball $\mathrm{ball}_U(v, r)$ around a vertex $v$ by $\mathrm{ball}_U(v, 0) = \{v\}$ and $\mathrm{ball}_U(v, r + 1) = \mathrm{ball}_U(v, r) \cup N_U(\mathrm{ball}_U(v, r))$; the centre $v$ need not lie in $U$.

Let $\varepsilon > 0$ be a real number and $R \in \mathbb{N}$ with $|E| < (1 + \varepsilon)^R$. Then every finite set $U \subseteq V$ is the union of a finite family of pairwise disjoint sets $B$ such that each $B$ contains a vertex $v$ with $\mathrm{ball}_B(v, r) = B$ for some $r \le R$, and the inner edges of $U$ that are inner edges of no $B$ number at most $\varepsilon$ times the inner edges of $U$. For $U = \emptyset$ the family is empty.

## Sources

- B. Awerbuch, *Complexity of network synchronization*, 1985.
- N. Linial and M. Saks, *Low diameter graph decompositions*, 1993.
