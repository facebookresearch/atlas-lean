# Nearest semi-orthogonal matrices

Let $m$ and $n$ be natural numbers (either may be zero), let $G$ be a real $m \times n$ matrix,
let $k = \min(m, n)$ and let $r = \operatorname{rank} G$. Write
$\langle A, B \rangle = \operatorname{tr}(A^{\mathsf{T}} B)$, call an $m \times n$ matrix $A$
semi-orthogonal if $A A^{\mathsf{T}} = I_m$ or $A^{\mathsf{T}} A = I_n$, and call a semi-orthogonal
$A$ nearest to $G$ if $\|A - G\|_F \le \|B - G\|_F$ for every semi-orthogonal $B$, where
$\|\cdot\|_F$ is the Frobenius norm. A thin singular value decomposition of $G$ is a triple
$(U, V, \sigma)$ of a real $m \times k$ matrix $U$ and a real $n \times k$ matrix $V$ with
$U^{\mathsf{T}} U = I_k$ and $V^{\mathsf{T}} V = I_k$, and weights $\sigma_1, \dots, \sigma_k \ge 0$,
in any order and zero weights included, such that
$G = U \operatorname{diag}(\sigma_1, \dots, \sigma_k) V^{\mathsf{T}}$. Let
$P(G) = U_r V_r^{\mathsf{T}}$ be the canonical polar factor, built from a compact singular value
decomposition $G = U_r \Sigma_r V_r^{\mathsf{T}}$ ($P(0) = 0$). Then:

1. For every semi-orthogonal $A$,
   $\|A - G\|_F^2 = k - 2 \langle A, G \rangle + \|G\|_F^2$.
2. For every thin singular value decomposition $(U, V, \sigma)$ of $G$:
   - every semi-orthogonal $A$ satisfies $\langle A, G \rangle \le \sigma_1 + \dots + \sigma_k$;
   - $U V^{\mathsf{T}}$ is semi-orthogonal and nearest to $G$;
   - if $r < k$, then $\sigma_j = 0$ for some $j$, and the matrix $V'$ obtained from $V$ by
     negating every column $j$ with $\sigma_j = 0$ makes $(U, V', \sigma)$ a thin singular value
     decomposition of $G$, with $U V'^{\mathsf{T}}$ semi-orthogonal and nearest to $G$, and
     $U V'^{\mathsf{T}} \ne U V^{\mathsf{T}}$.
3. There is exactly one semi-orthogonal matrix nearest to $G$ if and only if $r = k$.
4. If $r = k$, a matrix $A$ is semi-orthogonal and nearest to $G$ if and only if $A = P(G)$.

## Informally uses

- [Real singular value decomposition](../../singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md):
  mathematical prerequisite: a thin decomposition gives a minimizer $U V^{\mathsf T}$; at full
  rank ($r=k$), the compact product $U_r V_r^{\mathsf T}$ is the unique minimizer.
- [Duality of the spectral and nuclear norms](../../singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md):
  mathematical prerequisite, the bound $\langle A, G \rangle \le \sigma_1 + \dots + \sigma_k$ for
  matrices $A$ of spectral norm at most $1$.

## Sources

- J. Bernstein and L. Newhouse, "Old Optimizer, New Norm: An Anthology", arXiv:2409.20325 (version 2), Proposition 4, equation (17) (uniqueness if and only if full rank), and its proof in Appendix B, equations (44)–(47) (the bound and the sign change).
- N. J. Higham, Functions of Matrices: Theory and Computation, SIAM (2008), Chapter 8, Theorems 8.3–8.4.

The full rectangular statement is proved in the linked declaration.
