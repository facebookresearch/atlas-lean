# Factorization rank of a real matrix with bounded row norms

Let $m$ and $n$ be index
types, $B$ a real matrix with rows indexed by $m$ and columns indexed by $n$, and
$\beta \in \mathbb{R}$. The rank $\operatorname{rank}(B, \beta) \in \mathbb{N} \cup \{\infty\}$
is the least $k \in \mathbb{N}$ for which there are real matrices $U$, with rows $u_i$ indexed by
$i \in m$, and $V$, with rows $v_j$ indexed by $j \in n$, both with $k$ columns, such that

$$
B = U V^{\mathsf T} \quad \text{and} \quad \lVert u_i \rVert_2 \, \lVert v_j \rVert_2 \le \beta
\ \text{for all } i \in m,\ j \in n,
$$

with $\lVert \cdot \rVert_2$ the Euclidean norm of $\mathbb{R}^k$; it is $\infty$ when no $k$
admits such a factorization.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2, which defines it for square matrices as the smallest such integer and leaves the case with no factorization implicit.
