# Bottom-up separators of forests in an ordered DAG

Let $q \in \mathbb{N}$ and give each vertex $t \in \{0, \dots, q - 1\}$ a set $C(t)$ of children, each child smaller than $t$. For a set $X$ of vertices and a vertex $t$, let $D_X(t)$ be empty if $t \notin X$, and otherwise the set of the vertices reached from $t$ by repeatedly passing from a vertex to one of its children while staying in $X$, $t$ itself included.

Let $X$ be a set of vertices in which every vertex is a child of at most one vertex of $X$. Then for every $B \in \mathbb{N}$ there is a set $J \subseteq X$ with $B |J| \le |X|$ such that $|D_{X \setminus J}(t)| < B$ for every $t \in X \setminus J$. For $B = 0$ this forces $J = X$.
