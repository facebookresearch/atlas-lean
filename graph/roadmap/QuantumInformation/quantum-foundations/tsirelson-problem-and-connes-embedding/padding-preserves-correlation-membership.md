# Padding preserves quantum-approximate and commuting-operator membership

Let $N\ge 1$ be an integer, and let $P$ be a bipartite correlation with $N$ questions and eight answers per party. Let $n_A,n_B\ge N$ and $m_A,m_B\ge 8$ be integers. Number each question and answer set consecutively starting at $1$. Define $P'$ for $1\le x\le n_A$, $1\le y\le n_B$, $1\le a\le m_A$ and $1\le b\le m_B$ by

$$
P'(a,b\mid x,y)=\begin{cases}
P(a,b\mid\min\{x,N\},\min\{y,N\}) & \text{if }a\le 8\text{ and }b\le 8,\\
0 & \text{otherwise}.
\end{cases}
$$

For each $t\in\{qa,qc\}$, $P'\in C_t(n_A,n_B,m_A,m_B)$ if and only if $P\in C_t(N,N,8,8)$.

## Depends on

- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)

## Proof depends on

None.

## Sources

- H. Fu, C. A. Miller and W. Slofstra, "The membership problem for constant-sized quantum correlations is undecidable", Communications in Mathematical Physics 406(5), article 96, 2025, doi:10.1007/s00220-024-05229-7, arXiv:2101.11087v5, Section 7, padding step in the proof of Theorem 1.1 and the paragraph immediately following it.
