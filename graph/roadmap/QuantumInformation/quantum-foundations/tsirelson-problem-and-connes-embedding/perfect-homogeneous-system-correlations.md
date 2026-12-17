# Perfect correlations for a homogeneous binary linear system

Let $A$ be an $m\times n$ matrix over the two-element field $\mathbb F_2$, with $m,n\ge 1$ and exactly $\kappa\ge 1$ nonzero entries in each row. In row $i$, write the columns of those entries as $j_{i,0}<\cdots<j_{i,\kappa-1}$, where $0\le i<m$ and $0\le j_{i,s}<n$. Both parties use the same question set, the disjoint union of the row indices $0,\ldots,m-1$ and the variable labels $x_0,\ldots,x_{n-1}$, and both answer with vectors in $\mathbb F_2^\kappa$ indexed from $0$ to $\kappa-1$. A bipartite correlation assigns nonnegative probabilities to the answer pairs for each pair of questions, with total probability one for each question pair. It is perfect for the system $Av=0$, with $v\in\mathbb F_2^n$, if every answer pair of positive probability obeys the following rules. An answer $a$ to row $i$ assigns $a_s$ to $x_{j_{i,s}}$ for each $0\le s<\kappa$, and its bits must sum to zero in $\mathbb F_2$. An answer $a$ to the variable question $x_j$ assigns $a_{\kappa-1}$ to $x_j$, and its first $\kappa-1$ bits must be zero. The two assignments must give the same bit to every variable they both assign.

## Depends on

- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)

## Proof depends on

None.

## Sources

- H. Fu, C. A. Miller and W. Slofstra, "The membership problem for constant-sized quantum correlations is undecidable", Communications in Mathematical Physics 406(5), article 96, 2025, doi:10.1007/s00220-024-05229-7, arXiv:2101.11087v5, Section 4.1, Definition 4.1.
