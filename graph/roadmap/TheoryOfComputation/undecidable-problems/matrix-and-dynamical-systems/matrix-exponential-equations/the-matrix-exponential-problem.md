# The matrix-exponential problem

The matrix-exponential problem is the decision problem whose instances are square matrices $A_1,\dots,A_k,C$ with real algebraic entries and whose question is the solvability of $\exp(A_1t_1)\cdots\exp(A_kt_k)=C$ in nonnegative reals $t_1,\dots,t_k$.

A real algebraic number is given by a *code*: a polynomial $p \in \mathbb{Q}[X]$ and rational numbers $a, b$. The code *denotes* the real number $x$ when $x$ is algebraic over $\mathbb{Q}$, $p$ is its monic minimal polynomial, $a < x < b$, and $x$ is the only root of $p$ in the open interval $(a, b)$.

An instance of the *matrix-exponential problem* (MEP) consists of $k \ge 0$ square matrices $A_1,\dots,A_k$ and a target $C$, all of the same dimension $n \ge 0$, given entrywise by codes; $k$ and $n$ are part of the input. The instance is a *yes instance* when every code denotes a real number, so that the $A_i$ and $C$ decode to real matrices $R_1,\dots,R_k$ and $S$, and some real numbers $t_1,\dots,t_k\ge 0$ satisfy

$$
\exp(t_1R_1)\exp(t_2R_2)\cdots\exp(t_kR_k)=S,
$$

where $\exp(M)=\sum_{j\ge0}M^j/j!$ and the product is taken in the order of the input. For $k = 0$ the product is the identity matrix, and for $n = 0$ every matrix is the empty matrix.

## Remarks

The source's claims beyond the statement above. The [commutative case](../matrix-exponential-commutative-iff-of-de.md) restricts the instances to those whose decoded matrices $R_1,\dots,R_k$ pairwise commute, and the source shows "that this problem is undecidable in general, but decidable under the assumption that the matrices $A_1, \dots, A_k$ commute" (Abstract; Theorems 12–14 of Section 4). The undecidability is [stated on its own page](the-matrix-exponential-problem-is-undecidable.md).

[Background and the generalised commutative case](README.md#context).

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, "Solvability of Matrix-Exponential Equations", in *Proceedings of the 31st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2016)*, ACM, 2016, pp. 798–806, doi:[10.1145/2933575.2934538](https://doi.org/10.1145/2933575.2934538); numbering of arXiv:1601.05002v2 ([arXiv](https://arxiv.org/abs/1601.05002v2)): Section 1.2 (decision problems), the definition of the matrix-exponential problem and of its generalized version, and Theorems 12–14 of Section 4 (the generalized problem with commuting matrices reduces to a linear-exponential problem, which reduces to the algebraic-logarithmic integer programming problem of Definition 6, decided by Theorem 14).
- The same paper, numbering of arXiv:1601.05002v2: Section 1.2, Definition 4 and equation (1) (the matrix-exponential problem), and Section 2.1 (algebraic numbers represented by their minimal polynomial and a sufficiently precise numerical approximation).
