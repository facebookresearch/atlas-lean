# Impossible outcomes in the block measurement correspond to matrix mortality

Let $M_1,\ldots,M_{36}$ be integer $3\times3$ matrices and let $c$ be a positive integer satisfying $\sum_{j=1}^{36}M_j^{\mathsf T}M_j=c^2I_3$, where $\mathsf T$ denotes transpose and $I_r$ denotes the $r\times r$ identity matrix. Put $M_{37}=\cdots=M_{40}=0_{3\times3}$, with $0_{r\times s}$ denoting the $r\times s$ zero matrix. For $1\le j\le8$, stack $M_j,M_{8+j},M_{16+j},M_{24+j},M_{32+j}$ vertically in that order to obtain a $15\times3$ matrix $C_j$, and set $A_j=\frac{4}{5c}[\,C_j\;0_{15\times12}\,]$. Let $A_9$ be block diagonal with blocks $\frac35 I_3$ and $I_{12}$ in that order. Fix a full-rank density matrix $\rho$ on $\mathbb C^{15}$. For a nonempty word $w=(j_1,\ldots,j_n)$ over $\{1,\ldots,9\}$, set $B_w=A_{j_n}\cdots A_{j_1}$ and let $p_w=\operatorname{tr}(B_w\rho B_w^\dagger)$ be its probability when the measurement with Kraus matrices $A_1,\ldots,A_9$ is repeated on its own output; $\dagger$ denotes conjugate transpose. There exists a word $w$ with $p_w=0$ if and only if $M_1,\ldots,M_8$ are mortal, meaning that some nonempty word $v=(i_1,\ldots,i_k)$ over $\{1,\ldots,8\}$ satisfies $M_{i_k}\cdots M_{i_1}=0_{3\times3}$. For any such $v$, the matrix $B_v$ is strictly lower triangular, and concatenating $m$ copies of $v$ for some $1\le m\le15$ gives an outcome word of probability zero. Conversely, deleting all occurrences of $9$ from a word of probability zero leaves a nonempty word whose corresponding product of the $M_i$ is zero.

## Depends on

- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [The matrix mortality problem](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/the-matrix-mortality-problem.md)

## Proof depends on

- [Normalization of the nine rational block matrices](nine-block-kraus-normalization.md)

## Sources

- J. Eisert, M. P. Müller and C. Gogolin, "Quantum measurement occurrence is undecidable", Physical Review Letters 108(26), 260501 (2012), doi:10.1103/PhysRevLett.108.260501, arXiv:1111.3965v3, p. 2, Eq. (2) and the full-rank argument immediately after it; pp. 2–3, Eqs. (8)–(9) and both directions of the reduction after Eq. (9).
