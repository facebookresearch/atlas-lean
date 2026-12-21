# Matrix-exponential equations

Solvability of equations $\exp(A_1t_1)\cdots\exp(A_kt_k)=C$ in nonnegative real times: decidable for commuting matrices, undecidable in general.

- [The matrix-exponential problem](the-matrix-exponential-problem.md)
- [The matrix-exponential problem is undecidable](the-matrix-exponential-problem-is-undecidable.md)

## Context

The MEP is a continuous analogue of solving multiplicative matrix equations $A_1^{m_1}\cdots A_k^{m_k}=C$ in nonnegative integers, and it models reachability in linear hybrid automata whose modes follow linear differential equations $\dot x=A_ix$ for durations $t_i$.

In the commutative case the problem is decidable, even in a generalized form with complex algebraic entries and with linear constraints on the real and imaginary parts of the $t_i$; the proof reduces it to a linear-exponential problem and then to integer programming with linear forms in logarithms, using theorems of Baker, Kronecker, Lindemann and Masser.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, "Solvability of Matrix-Exponential Equations", in *Proceedings of the 31st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2016)*, ACM, 2016, pp. 798–806, doi:[10.1145/2933575.2934538](https://doi.org/10.1145/2933575.2934538); numbering of arXiv:1601.05002v2 ([arXiv](https://arxiv.org/abs/1601.05002v2)): Section 1.2 (decision problems), the definition of the matrix-exponential problem and of its generalized version, and Theorems 12–14 of Section 4 (the generalized problem with commuting matrices reduces to a linear-exponential problem, which reduces to the algebraic-logarithmic integer programming problem of Definition 6, decided by Theorem 14).
