# A fixed system of Laurent divisibility constraints is undecidable

Let $R=\mathbb{Z}[X,X^{-1}]$ be the ring of finite sums of integer multiples of $X^r$, with $r\in\mathbb{Z}$, coefficientwise addition, and $X^rX^s=X^{r+s}$. Write $p\mid F$ when $F=pH$ for some $H\in R$; thus $0\mid F$ means $F=0$. There exist positive integers $n,k$, fixed divisors $p_j\in\{0,(X-1)^2,(X-1)^3\}$ for $1\le j\le k$, and fixed coefficients $f_{ij}\in R$ for $1\le i\le n$ and $1\le j\le k$, with the following property. No algorithm can take as input $f_{01},\ldots,f_{0k}\in R$, each given by its finite list of nonzero exponent–coefficient pairs, and decide whether a single tuple $(z_1,\ldots,z_n)\in\mathbb{Z}^n$ satisfies

$$
p_j\mid \left(\sum_{i=1}^{n}X^{z_i}f_{ij}\right)-f_{0j}
\qquad\text{for every }1\le j\le k.
$$

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Laurent divisibility encodes integer addition](laurent-divisibility-encodes-addition.md)
- [Laurent divisibility encodes integer multiplication](laurent-divisibility-encodes-product.md)

## Sources

- R. Dong, "Linear equations with monomial constraints and decision problems in abelian-by-cyclic groups", Proceedings of the 2025 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2025), SIAM (2025), doi:10.1137/1.9781611978322.59; arXiv:2406.08480v3, Section 3, Proposition 3.1 and its proof, pp. 6–8.
