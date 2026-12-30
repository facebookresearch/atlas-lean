# Border relations with tails in the order ideal

Let $K$ be a field, $P=K[x_1,\ldots,x_n]$ with $n\geq1$, and $O=\{t_1,\ldots,t_\mu\}$ a finite nonempty order ideal of monomials, with border $\partial O=\{b_1,\ldots,b_\nu\}$. An **$O$-border prebasis** consists of one polynomial for each border monomial, of the form

$$g_j=b_j-\sum_{i=1}^{\mu}\gamma_{ij}t_i,\qquad \gamma_{ij}\in K\quad(1\leq j\leq\nu).$$

The column indexed by $j$ supplies exactly the coefficients for rewriting $b_j$. This definition specifies the allowed shape of the relations, without asserting a quotient-basis property.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [The linear combination map for a finite family](../../../../LinearAlgebra/bases-and-dimension/linear-combinations-and-spans/linear-combination-map-for-a-finite-family.md)

## Proof depends on

None; this is a definition.

## Expansion

- The family of coefficient columns $c_j:O\to K$, with $c_j(t_i)=\gamma_{ij}$ for each $b_j\in\partial O$.

## Related results

- [Generator minus its representation in a monomial basis](../../ideals-of-points-and-standard-monomials/interpolation-defect.md)
- [Agreement of linear combination maps on a finite index set](../../../../LinearAlgebra/bases-and-dimension/linear-combinations-and-spans/agreement-of-linear-combination-maps-on-a-finite-index-set.md)

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Definition 2.1(c), p. 4.
- S. Kaspar, [*Computing border bases without using a term ordering*](https://arxiv.org/pdf/1104.2724v1), Beitr. Algebra Geom. 54 (2013), 211–223; arXiv:1104.2724v1, Definition 2.2(a), p. 2.
