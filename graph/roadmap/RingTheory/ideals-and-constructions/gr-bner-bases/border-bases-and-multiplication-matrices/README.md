# Border bases and commuting multiplication matrices

Choose a finite nonempty set $O$ of monomials closed under divisors in a polynomial ring over a field. Multiplying a member by one variable either stays inside $O$ or reaches its border. A border prebasis assigns a linear combination of $O$ to each of those border monomials. Which choices make the classes of $O$ a basis of the quotient? The multiplication matrices give equations on the coefficients: each pair must commute. There is no prescribed term order. The five-point example below shows why that distinction matters.

## Monomials, border relations and quotient bases

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Border relations with tails in the order ideal](prebasis.md)
- [When a border prebasis is a basis for an ideal](border-basis.md)
- [A vector space complement test for a border basis](complement-test.md)
- [The quotient monomial basis determines the border relations](unique-and-generating.md)

## Equations on the coefficients

- [A border prebasis with independent coefficients](generic-relations.md)
- [Columns of the generic multiplication matrices](matrix-columns.md)
- [Commutator equations on the border coefficients](coefficient-ring.md)
- [A free basis over the ring of border coefficients](universal-family.md)
- [Commuting coefficient tables classify the border bases over the field](specializing.md)

## Comparison with standard monomials

- [A border basis whose monomials are not standard for any term order](five-point-example.md)

## Related results

- [Gröbner basis](../is-groebner-basis.md)
- [Generator minus its representation in a monomial basis](../../ideals-of-points-and-standard-monomials/interpolation-defect.md)
- [Monomial ideals in a polynomial ring](https://github.com/facebookresearch/atlas-lean/blob/6b544d3b5b647b611090c77289a52e689dd5dd06/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [Total arrow degree on the border coefficients](total-arrow-degree.md)
- [Generic border relations are homogeneous in total arrow degree](generic-relations-arrow-homogeneity.md)
- [The degree-filtered generic border prebasis](degree-filtered-generic-prebasis.md)
- [The homogeneous generic border prebasis](homogeneous-generic-prebasis.md)

## Sources

- S. Kaspar, [*Computing border bases without using a term ordering*](https://arxiv.org/pdf/1104.2724v1), Beitr. Algebra Geom. 54 (2013), 211–223; arXiv:1104.2724v1, §2, Definitions 2.1–2.2, Proposition 2.3, and Example 2.6, pp. 2–3.
- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, §2, Definition 2.1 and Assumption 2.2, p. 4; §3, Definitions 3.1 and 3.3 and Theorem 3.2, pp. 6–7.
