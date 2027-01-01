# Four diagonal integer matrices complete the Gram sum

Let $M_1,\ldots,M_8$ be integer $3\times3$ matrices. Set $P_1=\operatorname{diag}(-1,1,1)$, $P_2=\operatorname{diag}(1,-1,1)$, and $P_3=\operatorname{diag}(1,1,-1)$. Define $M_{8r+j}=M_jP_r$ for $1\le r\le3$ and $1\le j\le8$. There exist a positive integer $c$ and diagonal integer $3\times3$ matrices $M_{33},\ldots,M_{36}$ such that

$$
\sum_{j=1}^{36}M_j^{\mathsf T}M_j=c^2I_3,
$$

where $\mathsf T$ denotes transpose and $I_3$ is the $3\times3$ identity matrix.

## Depends on

None.

## Proof depends on

- [Single-coordinate sign flips diagonalize the Gram sum](sign-flip-gram-diagonalization.md)
- [Lagrange's four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Sources

- J. Eisert, M. P. Müller and C. Gogolin, "Quantum measurement occurrence is undecidable", Physical Review Letters 108(26), 260501 (2012), doi:10.1103/PhysRevLett.108.260501, arXiv:1111.3965v3, p. 2, paragraph between Eqs. (7) and (8).
