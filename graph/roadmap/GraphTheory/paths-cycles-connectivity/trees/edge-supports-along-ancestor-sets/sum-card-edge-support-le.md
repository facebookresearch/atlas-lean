# Total support of vectors on subtree edges

Let $V$ be a finite type with decidable equality and $E$ a finite type of edges, each edge $e$ with end points $\mathrm{end}_1(e), \mathrm{end}_2(e) \in V$. For each vertex $x$ let $A(x) \subseteq V$ be a finite set (for a rooted tree, the vertices on the path from $x$ to the root, both included), and for a vertex $u$ let $T(u)$ be the set of the edges with an end point $x$ such that $u \in A(x)$. Let $K$ be a type with a zero element and decidable equality, and for $y : E \to K$ let $\mathrm{supp}(y)$ be the set of the edges $e$ with $y(e) \ne 0$.

Let $r \in \mathbb{N}$ with $|A(x)| \le r$ for every vertex $x$, let $P \subseteq V$ be a finite set with $|P| \le 2r$, and let $y_u : E \to K$, for $u \in V$, satisfy $\mathrm{supp}(y_u) \subseteq T(u)$ for every $u \notin P$. Then

$$\sum_{u \in V} |\mathrm{supp}(y_u)| \le 4 r |E|.$$
