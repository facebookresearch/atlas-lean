# Koetter–Médard algebraic network coding

A linear network code delivers all source symbols to a receiver exactly when that receiver's transfer matrix, a matrix of polynomials in the coding coefficients, has full row rank at the chosen coefficients; solvability over large fields reduces to non-vanishing of a product of minors.

**Theorem (Koetter–Médard, 2003).** Let $G = (V, E)$ be a finite directed acyclic graph with unit-capacity edges, a source $s$ with $h \ge 1$ message symbols over a finite field $\mathbb{F}_q$, and receivers $t_1, \ldots, t_d$ ($d \ge 1$), each demanding all $h$ symbols. A linear network code is given by a vector $\xi$ of coefficients: an $h \times |E|$ source matrix $A$ (injecting the message symbols into the edges leaving $s$), an $|E| \times |E|$ local coding matrix $F$ (edge $e'$ carries $\sum_e F_{e e'}$ times the symbol on $e$, over edges $e$ entering the tail of $e'$), and for each receiver the $|E| \times m_j$ selection matrix $B_j$ of its $m_j$ incoming edges. Acyclicity makes $I - F$ invertible, and the transfer matrix

$$
M_j(\xi) = A (I - F)^{-1} B_j \in \mathbb{F}_q[\xi]^{h \times m_j}
$$

maps the message vector to the symbols observed by $t_j$. Then:

1. at a given coefficient assignment $\xi_0$, receiver $t_j$ can recover all $h$ symbols (which holds if and only if recovery admits a linear decoding map; the unique inverse on the image of $x \mapsto x M_j(\xi_0)$ is linear, though arbitrary extensions off the image need not be) if and only if $M_j(\xi_0)$ has rank $h$, i.e. some $h \times h$ minor of $M_j(\xi_0)$ is nonzero;
2. there is a coefficient assignment over some finite extension of $\mathbb{F}_q$ at which all receivers decode if and only if, for each $j$, the matrix $M_j(\xi)$ has rank $h$ over the field of rational functions $\mathbb{F}_q(\xi)$; in that case, choosing for each $j$ an $h \times h$ minor $\Delta_j(\xi)$ that is a nonzero polynomial, all receivers decode at every point $\xi_0$ over an extension field $\mathbb{F}_{q'}$ with $\prod_j \Delta_j(\xi_0) \ne 0$, and such points exist in every field $\mathbb{F}_{q'}$ whose size exceeds the degree of $\prod_j \Delta_j$ in each single variable.

## Expansion

Express the edge signals as a linear system with matrix $F(\xi)$; acyclicity makes $F$ nilpotent, so $(I - F)^{-1} = \sum_{k} F^k$ is a matrix of polynomials whose entries sum over paths. Item 1 is linear algebra: the observations are $x M_j(\xi_0)$, which determine $x$ exactly when the linear map $x \mapsto x M_j(\xi_0)$ is injective (in which case any left inverse matrix decodes linearly, while a nonlinear extension off the image can still agree on the image). For item 2, a nonzero polynomial over $\mathbb{F}_q$ has a non-root in any field whose size exceeds its degree in each variable (coordinatewise counting), and a non-root of the product of the chosen nonzero minors gives full rank at every receiver; conversely full rank at a point implies full rank over $\mathbb{F}_q(\xi)$. Existence of full-rank transfer matrices over $\mathbb{F}_q(\xi)$ (i.e., existence of at least one nonzero $h \times h$ minor per receiver, rather than nonvanishing of any fixed pre-selected minor) is governed by min-cuts, which is the multicast existence theorem stated on a separate page and not repeated here.

Key unstated prerequisites needed before this node is ready for formalization:

- Transfer matrices of linear network codes on acyclic graphs, with source injection and receiver selection matrices.
- Rank of polynomial matrices over a field of rational functions and its specialization at points.
- Existence of non-roots of a nonzero multivariate polynomial over fields larger than its degree in each variable.

## Depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Proof depends on

- [Linear code](../../error-correcting-codes/linear-codes/linear-code.md)

## Sources

- R. Koetter and M. Médard, "An algebraic approach to network coding", *IEEE/ACM Transactions on Networking* 11(5) (2003), 782–795, [doi:10.1109/TNET.2003.818197](https://doi.org/10.1109/TNET.2003.818197) (the transfer-matrix formulation and the algebraic criterion for solvability of the multicast problem).
