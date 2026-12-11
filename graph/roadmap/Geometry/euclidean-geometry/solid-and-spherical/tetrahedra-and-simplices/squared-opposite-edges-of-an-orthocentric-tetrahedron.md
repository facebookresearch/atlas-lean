# Orthocentric tetrahedra and sums of squared opposite edges

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$ (a metric space that is a normed additive torsor over $V$), and let $A_0, A_1, A_2, A_3 \in P$ be affinely independent, the vertices of a tetrahedron. Write $A_iA_j$ for the distance between $A_i$ and $A_j$. The tetrahedron is [orthocentric](orthocentric-tetrahedra.md), that is, each of its three pairs of opposite edges is orthogonal, if and only if

$$A_0A_1^2 + A_2A_3^2 = A_0A_2^2 + A_1A_3^2 = A_0A_3^2 + A_1A_2^2.$$

## Proof sketch

Derived, not stated in the source in this form: for any four points $A, B, C, D$, expanding $XY^2 = \langle X - Y, X - Y \rangle$ gives $AC^2 + BD^2 - AD^2 - BC^2 = 2\langle B - A, C - D \rangle$. So two of the three sums agree exactly when the remaining pair of opposite edges is orthogonal; for instance $A_0A_2^2 + A_1A_3^2 = A_0A_3^2 + A_1A_2^2$ exactly when $\langle A_1 - A_0, A_2 - A_3 \rangle = 0$.

## Sources

- A. L. Edmonds, M. Hajja and H. Martini, [*Orthocentric simplices and their centers*](https://arxiv.org/abs/math/0508080v1), *Results in Mathematics* 47 (2005), 266–295, Theorem 3.1(a): a simplex is orthocentric if and only if $(A_i - A_k) \cdot (A_j - A_k)$ does not depend on $i$ and $j$ for pairwise distinct $i, j, k$. For a tetrahedron, writing each such dot product as half of $A_iA_k^2 + A_jA_k^2 - A_iA_j^2$ turns this into the equality of the three sums.
