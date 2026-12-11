# Vanishing ideals of Cartesian multiset grids

A point of a grid can carry a different multiplicity in each coordinate. Its vanishing condition then tests a box of coefficients in a polynomial translated to that point. Taking the intersection of those ideals gives a quotient of dimension equal to the product of the coordinate sizes counted with multiplicity. Reduction by one monic polynomial in each coordinate gives a unique bounded remainder.

## Conditions at a point and on a grid

- [Polynomial coefficients centered at a point](shifted-coefficients.md)
- [Vanishing of a box of coefficients at one point](point-box-ideal.md)
- [A shifted monomial basis for the quotient at one point](local-quotient-basis.md)
- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Point-box ideals at distinct grid points are comaximal](comaximal-point-ideals.md)
- [The quotient of the multiset-grid ideal and its dimension](grid-quotient.md)

## Reduction and nonvanishing

- [Degree-controlled reduction by the coordinate polynomials](degree-controlled-reduction.md)
- [Generators of the multiset-grid ideal and its unique bounded remainder](generators-and-normal-form.md)
- [The coordinate polynomials form a Gröbner basis for every monomial order](universal-groebner-basis.md)
- [A nonzero top coefficient forces a nonzero shifted coefficient on the grid](nonvanishing-shifted-coefficient.md)

## Related results

- [Combinatorial Nullstellensatz, Theorem 1.1](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eq-sum-mul-of-vanishing.md)
- [Combinatorial Nullstellensatz, Theorem 1.2](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eval-ne-zero.md)
- [Footprint bound for nonzero ordinary grid values](https://github.com/facebookresearch/atlas-lean/blob/7bdca78bbd085ff8965aefc2875939e8802063f3/MathlibExt/Combinatorics/PolynomialGridFootprint.lean#L100-L106), for counting ordinary values without multiplicities.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, equations (1)–(4), Theorems 1 and 6, Corollary 3 and Remarks 2 and 5, pp. 2–3; §2, the dimension and reduction proofs, pp. 4–5. Published in *Combinatorica* 32 (2012), 589–605.
