# Real Jordan form

For $a \in \mathbb{R}$ let $J_k(a)$ be the $k \times k$ [Jordan block](jordan-block.md) with eigenvalue $a$, and for $a, b \in \mathbb{R}$ let $RJ_k(a, b)$ be the real $2k \times 2k$ block matrix whose diagonal $2 \times 2$ blocks are $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$, whose blocks just above the diagonal are the $2 \times 2$ identity, and whose other blocks are zero. Let $A$ be a real $n \times n$ matrix.

1. Some real change of basis conjugates $A$ to a block-diagonal matrix whose blocks are of the forms $J_k(a)$ and $RJ_k(a, b)$, with $k \ge 1$ in every block and $b > 0$ in every block $RJ_k(a, b)$.
2. In every such presentation, for $k \ge 1$ the number of blocks $J_k(a)$ is $2 d_k - d_{k-1} - d_{k+1}$, where $d_j$ is the nullity of $(A - aI)^j$, and for $b > 0$ twice the number of blocks $RJ_k(a, b)$ is $2 D_k - D_{k-1} - D_{k+1}$, where $D_j$ is the nullity of $\big((A - aI)^2 + b^2 I\big)^j$.
3. Every complex Jordan form of $A$, with blocks of positive size, has as many blocks $J_k(a)$ at each real $a$ as such a presentation, and, for $b > 0$, as many blocks $J_k(a + ib)$ and as many blocks $J_k(a - ib)$ as blocks $RJ_k(a, b)$.

## Sources

- J. Labute, "The real Jordan canonical form and the rational canonical form", course notes for MATH 251, McGill University, <https://math.mcgill.ca/labute/courses/251.04/jordan3.pdf>, the theorem on the real Jordan canonical form and Corollary 1.
