# Entries of a matrix with a bounded-norm factorization are bounded

Let $B$ be a real matrix
with rows indexed by $m$ and columns indexed by $n$, and $\beta \in \mathbb{R}$. If
$\operatorname{rank}(B, \beta) < \infty$, so that $B = U V^{\mathsf T}$ with
$\lVert u_i \rVert_2 \lVert v_j \rVert_2 \le \beta$ for all rows, then

$$
|B_{ij}| = |u_i^{\mathsf T} v_j| \le \lVert u_i \rVert_2 \, \lVert v_j \rVert_2 \le \beta
$$

for all $i \in m$ and $j \in n$, by the Cauchy–Schwarz inequality.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2 (the definition of $\operatorname{rank}(B, \beta)$); derived here.
