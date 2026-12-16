# The ideal and coordinate polynomials of a Cartesian multiset grid

Let $F$ be a field and $n\geq1$. For each coordinate choose a finite nonempty subset $S_i\subset F$ and assign to each $a\in S_i$ a positive integer $m_i(a)$. Put $S=\prod_i S_i$, $d_i=\sum_{a\in S_i}m_i(a)$ and $m(s)=(m_i(s_i))_i$ for $s\in S$. The grid ideal and its coordinate polynomials are

$$I(S)=\bigcap_{s\in S}I(s,m(s)),\qquad g_i(x_i)=\prod_{a\in S_i}(x_i-a)^{m_i(a)}.$$

The number $d_i$ counts multiplicities, whereas $S_i$ indexes distinct field elements. In particular $g_i$ is monic of degree $d_i$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Vanishing of a box of coefficients at one point](point-box-ideal.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

Separate the finite support sets from their positive weights. The degree count uses a product of monic factors in just one variable.

## Related results

- [Combinatorial Nullstellensatz, Theorem 1.1](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eq-sum-mul-of-vanishing.md), for the distinct-point grid with every weight equal to one.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, the multiset notation, equation (3) on p. 2 and the degree computation on p. 3. Published in *Combinatorica* 32 (2012), 589–605.
