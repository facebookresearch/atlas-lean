# Properties of the canonical polar factor

Let $G$ be a real $m \times n$ matrix, let $k = \min(m, n)$ and $r = \operatorname{rank} G$, and let
$P(G) = U_r V_r^{\mathsf{T}}$ be its [canonical polar factor](rectangular-polar-factor.md), taken from a compact singular
value decomposition $G = U_r \Sigma_r V_r^{\mathsf{T}}$, the first $r$ columns of a full decomposition
$G = U \Sigma V^{\mathsf{T}}$ with columns $u_i$ and $v_i$ and diagonal entries $\sigma_i$ of $\Sigma$. Then:

1. $P(G)$ does not depend on the chosen decomposition, because
   $P(G) = G (G^{\mathsf{T}} G)^{+1/2} = (G G^{\mathsf{T}})^{+1/2} G$, where $(\cdot)^{+1/2}$ is the
   Moore–Penrose pseudo-inverse of the positive semidefinite square root.
2. $G = P(G) (G^{\mathsf{T}} G)^{1/2}$ with $(G^{\mathsf{T}} G)^{1/2} = V_r \Sigma_r V_r^{\mathsf{T}}$, and $P(G)$ is a partial isometry:
   $P(G)^{\mathsf{T}} P(G)$ is the orthogonal projection onto the row space of $G$ and
   $P(G) P(G)^{\mathsf{T}}$ the orthogonal projection onto its column space.
3. $P(G)$ is semi-orthogonal, that is $P(G) P(G)^{\mathsf{T}} = I_m$ or
   $P(G)^{\mathsf{T}} P(G) = I_n$, if and only if $r = k$.
4. If $G$ is square and invertible, $P(G) = U V^{\mathsf{T}}$ is the orthogonal factor $O$ of the
   unique decomposition $G = O S$ with $S$ symmetric positive definite, and
   $S = V \Sigma V^{\mathsf{T}} = (G^{\mathsf{T}} G)^{1/2}$.
5. $P(c G) = P(G)$ for every real $c > 0$.

The product "$U V^{\mathsf{T}}$" needs a stated decomposition. Read with a full decomposition it is
$U I_{m \times n} V^{\mathsf{T}}$, where $I_{m \times n}$ has ones on its diagonal, and this is the
thin product $\sum_{i \le k} u_i v_i^{\mathsf{T}}$. When $r = k$ the thin product equals $P(G)$ for
every choice of decomposition. When $r < k$ it does not: it is semi-orthogonal, $P(G)$ is not, and it
depends on the choice of the $u_i$ and $v_i$ with $\sigma_i = 0$.

In this comparison, let $M = G$. Amsel, Persson, Musco and Gower define
$\operatorname{polar}(M) = U V^{\mathsf{T}}$ and call it the
closest semi-orthogonal matrix to $M$; that description is exact only when $M$ has full rank
$r = k$. When $r < k$, $P(G)$ is not semi-orthogonal, and the nearest semi-orthogonal matrices,
treated in this section, are not unique.
Here "nearest" means minimizing the Frobenius distance.

## Sources

- N. Amsel, D. Persson, C. Musco and R. M. Gower, "The Polar Express: Optimal Matrix Sign Methods and Their Application to the Muon Algorithm", ICLR 2026, arXiv:2505.16932 (version 5), Section 1.1, equation (1), p. 2 (the singular-vector product convention), and the Notation paragraph at the end of Section 1, p. 4 (odd polynomials of a matrix through its rank-reduced singular value decomposition).
- N. J. Higham, Functions of Matrices: Theory and Computation, SIAM (2008), Chapter 8.

The two pseudoinverse identities, reconstruction, projection, rank and scaling properties, and the qualified nearest-matrix statement are proved in the linked declaration.
