# Monomial sums as alternating products in a Laurent module extension

Let $R=\mathbb{Z}[X,X^{-1}]$ be the ring of finite sums of integer multiples of $X^j$ for $j\in\mathbb{Z}$, with $X$ an indeterminate. Let $A=M/N$, where $N\subseteq M\subseteq R^d$ are $R$-spans of finite lists of vectors for an integer $d\ge 0$. Thus elements of $A$ are classes of vectors in $M$ modulo differences in $N$, with addition and scalar multiplication induced from $R^d$. Form the group $G=A\times\mathbb{Z}$ with multiplication $(a,b)(a',b')=(a+X^b a',b+b')$. For each integer $n\ge 1$ and each $f_0,\ldots,f_n\in A$, the equation

$$
\sum_{i=1}^n X^{z_i} f_i=f_0
$$

has a solution $(z_1,\ldots,z_n)\in\mathbb{Z}^n$ if and only if the equation

$$
\left(\prod_{i=1}^n (0,b_i)(f_i,0)\right)(0,b_{n+1})=(f_0,0)
$$

has a solution $(b_1,\ldots,b_{n+1})\in\mathbb{Z}^{n+1}$. The product is ordered from left to right in increasing $i$, and each $0$ denotes the additive identity in its coordinate.

## Depends on

- [Group](../../../group-basics/group.md)
- [Abelian group](../../../group-basics/abelian-group.md)

## Proof depends on

None.

## Sources

- R. Dong, "Linear equations with monomial constraints and decision problems in abelian-by-cyclic groups", Proceedings of the 2025 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2025), SIAM (2025), doi:10.1137/1.9781611978322.59; arXiv:2406.08480v3, Section 2, equation (4) and accompanying group law, pp. 5–6; Section 5, equations (18)–(20), pp. 11–12.
