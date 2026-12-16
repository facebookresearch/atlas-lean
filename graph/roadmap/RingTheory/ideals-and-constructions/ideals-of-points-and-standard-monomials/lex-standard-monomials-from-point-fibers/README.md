# Lexicographic standard monomials from point fibers

The vanishing ideal of a finite set of distinct rational points over a field need not come from a rectangular grid. With lexicographic order $X_1<X_2<\cdots<X_n$, group the points by their first coordinate. A monomial in the remaining variables contributes one position to a column for each fiber in which it is standard. The height of that column specifies exactly which powers of $X_1$ occur in the quotient basis.

## Finite staircases

- [Finite exponent staircases and their outside corners](staircases-and-corners.md)
- [Column heights of a finite staircase](columns.md)
- [Adding staircases by summing column heights](adding-columns.md)

## From the points to the quotient

- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Vanishing polynomials at the exterior corners](corner-relations.md)
- [Which monomials survive in the lexicographic quotient basis?](lex-basis.md)

## Related results

- [Generator minus its representation in a monomial basis](../interpolation-defect.md) starts from a chosen monomial basis; the fiber construction determines the lexicographic basis from the points.
- [The coordinate polynomials form a Gröbner basis for every monomial order](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/universal-groebner-basis.md) and [Generators of the multiset-grid ideal and its unique bounded remainder](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/generators-and-normal-form.md) concern Cartesian multiset grids. Here the points are distinct and need not form a product, and the variable order is fixed.

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §§1–4, pp. 1, 3–9; §5, pp. 9–10; §6, Theorem 1 and the quotient-basis argument on p. 10.
