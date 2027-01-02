# Finite intersection is decidable exactly when single-correlation membership is decidable

Fix positive integers $n_A,n_B,m_A,m_B$ and $t\in\{q,qs,qa,qc\}$. Let $C_t=C_t(n_A,n_B,m_A,m_B)$ be the corresponding correlation set with $n_A,n_B$ questions and $m_A,m_B$ answers for the two parties. Let $K=\mathbb R\cap\mathbb Q(\{\exp(2\pi i k/d):d\ge 1,\ 0\le k<d,\ d,k\in\mathbb Z\})$, where the field inside the intersection is generated over $\mathbb Q$ by the indicated roots of unity. Encode entries in $K$ by their minimal polynomials and rational isolating intervals, and encode finite sets of correlations by lists. The problem of deciding whether a single input correlation $P$ of the fixed size with entries in $K$ belongs to $C_t$ is decidable if and only if the problem of deciding whether an input finite set $F$ of such correlations satisfies $F\cap C_t\ne\varnothing$ is decidable.

## Depends on

- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- H. Fu, C. A. Miller and W. Slofstra, "The membership problem for constant-sized quantum correlations is undecidable", Communications in Mathematical Physics 406(5), article 96, 2025, doi:10.1007/s00220-024-05229-7, arXiv:2101.11087v5, Section 7, Proposition 7.1 and the preceding definition of the intersection problem.
