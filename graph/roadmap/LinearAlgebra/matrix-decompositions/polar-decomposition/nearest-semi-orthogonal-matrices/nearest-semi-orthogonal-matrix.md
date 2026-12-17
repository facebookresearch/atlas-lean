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
$P(G)$ be the canonical polar factor `Matrix.polarFactor`: from the full singular value
decomposition $G = \tilde U \tilde\Sigma \tilde V^{\mathsf{T}}$ that `real_singular_value_decomposition`
provides, with $\tilde U$ and $\tilde V$ orthogonal and $\tilde\Sigma$ the $m \times n$ matrix with
diagonal entries $s_i \ge 0$ and zeros elsewhere, it is $P(G) = \tilde U D \tilde V^{\mathsf{T}}$, where $D$
is the $m \times n$ matrix with $D_{ii} = 1$ when $s_i > 0$ and all other entries $0$ (so $P(0) = 0$, by `Matrix.polarFactor_zero`).
Write $G = U_r \Sigma_r V_r^{\mathsf{T}}$ for a compact singular value decomposition of $G$. Then:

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
  mathematical prerequisite: thin forms give minimizers by part (2) of `nearest_semi_orthogonal`;
  $P(G)$ is a minimizer when $r = k$ by part (4).
- [Duality of the spectral and nuclear norms](../../singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md):
  mathematical prerequisite, the bound $\langle A, G \rangle \le \sigma_1 + \dots + \sigma_k$, which
  item 2 proves for semi-orthogonal $A$ and every thin singular value decomposition.

## Sources

- J. Bernstein and L. Newhouse, "Old Optimizer, New Norm: An Anthology", arXiv:2409.20325 (version 2), Proposition 4, equation (17) (uniqueness if and only if full rank), and its proof in Appendix B, equations (44)–(47) (the bound and the sign change).
- N. J. Higham, Functions of Matrices: Theory and Computation, SIAM (2008), Chapter 8, Theorems 8.3–8.4.

The full rectangular statement is proved in the linked declaration.
