# Intersections of spans of independent monomial classes

**Lemma (Li–Zhang–Dong, §3.1, Lemma 2, pp. 3–4).** Let $F$ be a field of characteristic zero, let $R=F[x_1,\ldots,x_d]$ with $d\ge 1$, and let $I$ be an ideal of $R$. Suppose $T$ is a finite set of monomials for which the family $(t+I)_{t\in T}$ is linearly independent over $F$. For $m\ge 1$ and subsets $T_1,\ldots,T_m$ of $T$, let $V_i$ be the $F$-span of the classes $t+I$ with $t\in T_i$. Then

$$\bigcap_{i=1}^m V_i = \operatorname{span}_F\{t+I : t\in\bigcap_{i=1}^m T_i\}.$$

**Proof.** For two subsets, write a class in both spans as a linear combination over each subset. Subtract the two expressions. Independence forces the coefficients of monomials in only one subset to vanish, so the class is in the span of the common monomials. Conversely, each common monomial class belongs to both spans. The case $m=1$ is immediate. Induct on $m$ by applying the two-subset case to the intersection of the first $m-1$ subsets and the last subset.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §3.1, Lemma 2 and its proof, pp. 3–4. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
