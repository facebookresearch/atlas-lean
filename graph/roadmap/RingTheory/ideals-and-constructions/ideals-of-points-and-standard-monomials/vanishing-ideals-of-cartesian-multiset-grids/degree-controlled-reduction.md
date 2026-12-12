# Degree-controlled reduction by the coordinate polynomials

For a Cartesian multiset grid in $F^n$ over a field, take $n\geq1$, finite nonempty coordinate supports, positive multiplicities and the resulting monic coordinate polynomials $g_i$ of degrees $d_i$. For every $f\in F[x_1,\ldots,x_n]$ there are $r,h_1,\ldots,h_n$ with

$$f=r+\sum_{i=1}^n h_i g_i.$$

Every monomial of $r$ has exponent less than $d_i$ in coordinate $i$, simultaneously for all $i$. Each nonzero $h_i$ satisfies $\deg(h_i)+d_i\leq\deg(f)$, where these are total degrees. For $f=0$ all terms may be zero. If $f$ and all $g_i$ have coefficients in a common subring of $F$, the reduction can be carried out with all $h_i$ and $r$ over that subring.

## Depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)

## Proof depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Division algorithm for multivariate polynomials](../../gr-bner-bases/division-algorithm.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)

## Expansion

Replace a factor $x_i^{d_i}$ by $x_i^{d_i}-g_i$ and record the removed multiple. The replacement strictly lowers the degree of that factor. Track the degrees of the recorded multiples; monicity avoids division by nonunits of the coefficient subring.

## Related results

- [Combinatorial Nullstellensatz, Theorem 1.1](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eq-sum-mul-of-vanishing.md), for the degree control in the ordinary vanishing case.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, Theorem 1 and Remark 5, p. 3, with the reduction argument in §2, p. 5. Published in *Combinatorica* 32 (2012), 589–605.
