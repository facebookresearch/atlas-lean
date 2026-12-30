# Vertices of the path extracted from a walk

Let $G$ be a simple undirected graph on a vertex set $V$ with decidable equality. Let $p$ be any finite walk from $u$ to $v$ in $G$, where $u,v\in V$ may coincide. Write $S(p)$ for its list of vertices, including both endpoints.

Write $P(p)$ for the following simple path from $u$ to $v$. A walk of length zero gives the one-vertex path. Otherwise let $q$ be the path assigned to the walk with its first edge removed. If $u$ occurs in $q$, then $P(p)$ is the suffix of $q$ starting at $u$. If not, $P(p)$ consists of the first edge of $p$ followed by $q$.

Every vertex in $S(P(p))$ occurs in $S(p)$:

$$
\forall x\in V,\qquad x\in S(P(p))\ \Longrightarrow\ x\in S(p).
$$

Source: Mathlib, [Paths, lines 985–987](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Paths.lean#L985-L987 "SimpleGraph.Walk.support_toPath_subset_support"), with [the definition of the extracted path, lines 937–968](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Paths.lean#L937-L968).
