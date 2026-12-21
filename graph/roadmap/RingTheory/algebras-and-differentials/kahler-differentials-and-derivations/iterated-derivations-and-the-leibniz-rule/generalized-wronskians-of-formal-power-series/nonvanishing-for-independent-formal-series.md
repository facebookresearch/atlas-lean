# An independent family of formal power series has a nonzero generalized Wronskian

Let $K$ be a field of characteristic zero and $m,n\geq1$. If $f_1,\ldots,f_n\in K[[x_1,\ldots,x_m]]$ are linearly independent over the coefficient field $K$, then there is a choice of mixed partial derivatives $\Delta_0,\ldots,\Delta_{n-1}$, with the total differentiation order of $\Delta_s$ at most $s$, for which

$$ \det\bigl(\Delta_s(f_j)\bigr)_{0\leq s<n,\;1\leq j\leq n}\neq0\quad\text{in }K[[x_1,\ldots,x_m]]. $$

The nonvanishing is an assertion about the formal series itself. The choice of row operators may depend on the family.

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), with scalars in $K$.

## Proof depends on

- [Separating the leading exponents by an invertible column change](separating-the-leading-exponents.md)
- [Choosing falling-factorial rows with nonzero determinant](nonzero-determinant-for-admissible-falling-factorial-rows.md)
- [Formal differentiation in one chosen variable](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/first-partial-as-a-derivation.md), for linearity over the coefficient field.
- [Iterated partial derivative of a multivariate power series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), for multiplicativity under a constant invertible change of columns.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Factorial-weighted coefficient of an iterated partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/factorial-smul-coeff-iterated-pderiv.md), for iterated mixed derivatives on terms.
- The fixed-row formula relating the Wronskian of the leading monomials to the falling-factorial determinant in (4), p. 5.
- Transfer of a nonzero Wronskian of leading monomials to the leading term of the Wronskian of the series for those same row operators (p. 5).

## Expansion

Track the constant change of columns through each mixed derivative and the determinant. For the chosen rows justify the monomial formula even when a derivative kills some inputs. Show that any surviving determinant term involving a higher input monomial has strictly larger exponent in lexicographic order. Transfer nonvanishing for the same row operators, retaining the individual bound $s$ in row $s$.

## Related results

- [Folded Wronskian criterion for linear independence](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/folded-wronskian-criterion-for-linear-independence.md), which uses rescaled evaluation points rather than partial derivatives.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://arxiv.org/pdf/1301.6598v1), arXiv:1301.6598v1 (24 January 2013), Lemma 2, equations (1)–(2), p. 3; the operators (3), Theorem 3 and the column reduction, p. 4; leading terms, (4) and the Vandermonde argument, p. 5.
- The [arXiv record](https://arxiv.org/abs/1301.6598) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*The American Mathematical Monthly* **117** (2010), no. 8, 722–727](https://doi.org/10.4169/000298910X515785) (not read; unverified).
