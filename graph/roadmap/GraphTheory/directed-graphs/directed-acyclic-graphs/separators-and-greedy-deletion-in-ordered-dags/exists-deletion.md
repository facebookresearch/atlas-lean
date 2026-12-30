# Greedy deletion of vertices with several parents

Let $q \in \mathbb{N}$ and give each vertex $t \in \{0, \dots, q - 1\}$ a set $C(t)$ of children, each child smaller than $t$. For a set $S$ of vertices and a vertex $t$, let $p_S(t)$ be the number of vertices of $S$ of which $t$ is a child, let

$$\Phi(S) = \sum_{t \in S} \max(p_S(t) - 1, 0),$$

and let $\mathrm{shared}(S)$ be the set of the vertices $t \in S$ with $p_S(t) \ge 2$. Call $S$ stable if $\Phi(S) < \Phi(S \setminus \{z\}) + 2$ for every $z \in S$, that is, if deleting a single vertex never lowers $\Phi$ by two or more.

Then every set $S$ of vertices contains a set $H$ such that $S \setminus H$ is stable and

$$2 |H| + |\mathrm{shared}(S \setminus H)| \le \Phi(S).$$
