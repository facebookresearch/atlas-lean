# The matrix with the single entry 2 has no factorization with row-norm products at most 1

The $1 \times 1$ real matrix $B = [2]$ satisfies $\operatorname{rank}(B, 1) = \infty$: a
factorization $B = U V^{\mathsf T}$ would give
$2 = |u_1^{\mathsf T} v_1| \le \lVert u_1 \rVert_2 \lVert v_1 \rVert_2 \le 1$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.2 (the definition of $\operatorname{rank}(B, \beta)$); derived here.
