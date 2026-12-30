# Vertices touched by a set of edges

Let $V$ be a type with decidable equality and $E$ a type of edges, each edge $e$ with end points $\mathrm{end}_1(e), \mathrm{end}_2(e) \in V$. For each vertex $x$ let $A(x) \subseteq V$ be a finite set (for a rooted tree, the vertices on the path from $x$ to the root, both included), and for each edge $j$ let $P(j) \subseteq V$ be a finite set. For a finite set $M$ of edges, the vertices touched by $M$ form the set

$$\bigcup_{j \in M} \bigl( A(\mathrm{end}_1(j)) \cup A(\mathrm{end}_2(j)) \cup P(j) \bigr),$$

that is, the vertices $u$ for which some $j \in M$ has an end point $x$ with $u \in A(x)$, or has $u \in P(j)$.

Let $r \in \mathbb{N}$ with $|A(x)| \le r$ for every vertex $x$ and $|P(j)| \le 2r$ for every $j \in M$. Then at most $4 r |M|$ vertices are touched by $M$.
