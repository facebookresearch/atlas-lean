# An independent family of formal power series has a nonzero generalized Wronskian

Let $K$ be a field of characteristic zero and $m,n\geq1$. If $f_1,\ldots,f_n\in K[[x_1,\ldots,x_m]]$ are linearly independent over the coefficient field $K$, then there is a choice of mixed partial derivatives $\Delta_0,\ldots,\Delta_{n-1}$, with the total differentiation order of $\Delta_s$ at most $s$, for which

$$ \det\bigl(\Delta_s(f_j)\bigr)_{0\leq s<n,\;1\leq j\leq n}\neq0\quad\text{in }K[[x_1,\ldots,x_m]]. $$

The nonvanishing is an assertion about the formal series itself. The choice of row operators may depend on the family.

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), with scalars in $K$.

## Proof depends on

- [Reduction to distinct leading monomials](reduction-to-distinct-leading-monomials.md), for the change of columns over $K$ and the transfer of nonvanishing with the row operators unchanged.
- [A nonzero generalized Wronskian for monomials with distinct exponents](nonzero-wronskian-of-distinct-monomials.md), for the choice of mixed partials of order at most $s$ in each row $s$.

## Related results

- [Folded Wronskian criterion for linear independence](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/folded-reed-solomon-and-multiplicity-codes/folded-wronskian-criterion-for-linear-independence.md), which uses rescaled evaluation points rather than partial derivatives.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. Locator in the authors’ [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1): Theorem 3 on p. 4, with proof on pp. 4–5.
