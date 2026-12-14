# Formal degree of a depth-three presentation

The depth-three formal-degree count of a [depth-four circuit presentation](homogeneous-depth-four.md)
is the maximum of the numbers $a_i$ of factors in the top summands, with value
zero if there are no top summands. The count is defined for any presentation.

When the [bottom product fan-in is at most one](depth-four-product-fan-in.md),
the factors are affine linear forms: the degree-zero monomials are constants,
and the degree-one monomials are scalar multiples of single variables. The
presentation then describes a depth-three $\Sigma\Pi\Sigma$ circuit, a sum of
products of affine linear forms, with top fan-in $s$. The formal degree counts
all factors, including constant ones, not the degree of the output polynomial.

## Related topics

- [Product fan-in bounds for a depth-four circuit](depth-four-product-fan-in.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Depth Three Formal Degree le iff](depth-three-formal-degree-le-iff.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 2](https://eccc.weizmann.ac.il/report/2012/098/revision/2/download/): §7, introductory paragraph (p. 13), on formal degree: maxima at sum gates and sums at product gates. Here the affine factors are each counted once as inputs to the upper product.
