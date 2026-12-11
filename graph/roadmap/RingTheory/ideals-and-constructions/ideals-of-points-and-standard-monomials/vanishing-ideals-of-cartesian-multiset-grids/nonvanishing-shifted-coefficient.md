# A nonzero top coefficient forces a nonzero shifted coefficient on the grid

Let $F$ be a field and $n\geq1$. Let $f\in F[x_1,\ldots,x_n]$ have total degree $\sum_i t_i$, with $t_i\geq0$ integers and nonzero coefficient of $\prod_i x_i^{t_i}$. Choose finite nonempty $S_i\subset F$ with positive weights, and suppose $d_i=\sum_{a\in S_i}m_i(a)>t_i$ for every $i$. Then some $s\in\prod_i S_i$ and some $u\in\mathbb N^n$ satisfy

$$u_i<m_i(s_i)\quad\text{for every }i,\qquad f_u(s)\ne0.$$

Equivalently $f\notin I(S)$. The witness may have positive order: it need not be the constant coefficient $f(s)$.

## Depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Polynomial coefficients centered at a point](shifted-coefficients.md)
- [Vanishing of a box of coefficients at one point](point-box-ideal.md)

## Proof depends on

- [Generators of the multiset-grid ideal and its unique bounded remainder](generators-and-normal-form.md)
- [Degree-controlled reduction by the coordinate polynomials](degree-controlled-reduction.md)
- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Polynomial coefficients centered at a point](shifted-coefficients.md)

## Expansion

If $f$ were in the grid ideal its bounded remainder would vanish. In the degree-controlled combination of the $g_i$, a term at the total degree of $f$ must take the leading pure power from its coordinate generator. No such term contributes to the specified exponent vector.

## Related results

- [Combinatorial Nullstellensatz, Theorem 1.2](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eval-ne-zero.md), where a nonzero value itself is the witness.
- [Footprint bound for nonzero ordinary grid values](https://github.com/facebookresearch/atlas-lean/blob/7bdca78bbd085ff8965aefc2875939e8802063f3/MathlibExt/Combinatorics/PolynomialGridFootprint.lean#L100-L106), which counts ordinary nonzero evaluations.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, Theorem 6, p. 3, and its first proof in §2 on p. 5. Published in *Combinatorica* 32 (2012), 589–605.
