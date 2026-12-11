# The coordinate polynomials form a Gröbner basis for every monomial order

Over a field $F$, let $S$ be a Cartesian multiset grid in $n\geq1$ variables, with finite nonempty coordinate sets and positive weights. For **every** monomial order, the polynomials $g_i=\prod_{a\in S_i}(x_i-a)^{m_i(a)}$ form a Gröbner basis of $I(S)$. In particular, for any nonzero $f\in I(S)$ its leading monomial for that order is divisible by $x_i^{d_i}$ for at least one $i$.

## Depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)
- [Generators of the multiset-grid ideal and its unique bounded remainder](generators-and-normal-form.md)

## Proof depends on

- [Generators of the multiset-grid ideal and its unique bounded remainder](generators-and-normal-form.md)
- [Degree-controlled reduction by the coordinate polynomials](degree-controlled-reduction.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)

## Expansion

Each replacement of a pure power in a monomial produces only smaller monomials for the chosen order. A leading monomial not divisible by any of the pure leading powers would survive reduction, contradicting the zero remainder.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, Corollary 3, p. 3, and its proof in §2 on p. 5. Published in *Combinatorica* 32 (2012), 589–605.
