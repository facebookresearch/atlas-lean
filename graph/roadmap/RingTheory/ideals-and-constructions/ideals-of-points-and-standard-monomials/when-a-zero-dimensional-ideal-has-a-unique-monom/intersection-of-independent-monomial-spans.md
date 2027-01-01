# Intersecting spans of subsets of independent monomial classes

**Lemma (Li–Zhang–Dong, §3.1, Lemma 2).** Let $R=F[x_1,\ldots,x_d]$ be a polynomial ring in $d\ge 1$ variables over a field $F$ of characteristic zero, and let $I$ be an ideal of $R$. Suppose $T$ is a finite set of monomials whose residue classes in $R/I$ are linearly independent over $F$. For $m\ge 1$, let $T_1,\ldots,T_m$ be subsets of $T$, and set $V_i=\operatorname{span}_F\{t+I:t\in T_i\}$. Then

$$
\bigcap_{i=1}^m V_i=\operatorname{span}_F\left\{t+I:t\in\bigcap_{i=1}^m T_i\right\}.
$$

For two subsets, subtract the two expressions for an element of the intersection. Linear independence forces the coefficients on monomials belonging to only one subset to vanish. Thus the common monomials suffice to express the element. Conversely, each common monomial class belongs to both spans. Repeating the two-subset argument proves the formula for all $m\ge 1$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §3.1, Lemma 2 and its proof, pp. 3–4. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
