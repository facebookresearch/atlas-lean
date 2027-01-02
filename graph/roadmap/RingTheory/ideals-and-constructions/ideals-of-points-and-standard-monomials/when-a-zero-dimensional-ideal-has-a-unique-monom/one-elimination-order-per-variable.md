# Testing uniqueness with one elimination order per variable

Let $I$ be a zero-dimensional ideal in $R=F[x_1,\ldots,x_d]$, where $d\ge1$ and $F$ is a field of characteristic zero. For a monomial order $\prec$, let $N_\prec(I)$ consist of the monomials outside the initial ideal of $I$: no leading monomial of a nonzero polynomial of $I$ divides them.

For each $i$ choose a monomial order $\prec_i$ that eliminates $x_i$, meaning that $x_i$ exceeds every monomial involving only the other variables. The following conditions are equivalent:

1. Exactly one divisor-closed set of monomials has residue classes forming an $F$-basis of $R/I$.
2. The set $N_\prec(I)$ is the same for every monomial order $\prec$.
3. The $d$ sets $N_{\prec_1}(I),\ldots,N_{\prec_d}(I)$ coincide.

The comparison in the last condition is equality of sets of monomials, not equality of their cardinalities.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Initial ideal for a monomial order](../../initial-ideals-of-determinantal-ideals/initial-ideal.md)

## Proof depends on

- [A divisor test for uniqueness of a monomial quotient basis](dependence-at-the-corners.md), for the corner test on the common set.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), for passing from the separate elimination spans to their intersection.

The standard monomials for each order form a divisor-closed basis modulo $I$. For the implication from the chosen orders, §3.1 reuses the corner argument of Proposition 3, not an assumption that every divisor-closed basis arises from a term order.
- [Monomials preceding a corner in every elimination order divide it](common-elimination-predecessors-divide-corner.md), for bounding the intersection of the earlier-monomial sets by the proper divisors of the corner.
- [Intersecting spans of subsets of independent monomial classes](intersection-of-independent-monomial-spans.md), for expressing the corner class using monomials common to the earlier-monomial sets.

## Expansion

For a corner of the common standard-monomial set, the elimination-order comparison bounds the intersection of the earlier-monomial sets by its proper divisors, and the span-intersection lemma identifies the span of that intersection. It remains to show that the corner class belongs to each earlier-monomial span, then apply the divisor test to obtain uniqueness and complete the equivalence.

## Related results

- [Lexicographic order and final segments of variables](../../gr-bner-bases/lex-le-vanish.md), for the lexicographic example.
- [Elimination Theorem](../../gr-bner-bases/elimination.md), for elimination by a Gröbner basis rather than a uniqueness criterion.
- [A border basis whose monomials are not standard for any term order](https://github.com/facebookresearch/atlas-lean/blob/291c448a0d8006d6b643f47ae0fa5a5253e937f9/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/border-bases-and-multiplication-matrices/five-point-example.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, p. 3 (standard monomials), and §3.1, pp. 4–5 (elimination order and Theorem 4). Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
