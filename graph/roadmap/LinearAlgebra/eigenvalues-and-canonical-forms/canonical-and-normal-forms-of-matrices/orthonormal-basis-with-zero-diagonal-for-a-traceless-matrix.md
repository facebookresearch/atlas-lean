# An orthonormal basis with zero diagonal for a traceless symmetric matrix

Let $d\ge1$ and let $A$ be a real symmetric $d\times d$ matrix with trace $0$. Then there is an orthonormal basis $e_1,\ldots,e_d$ of $\mathbb R^d$ with $e_i^{\mathsf T}Ae_i=0$ for every $i$.

## Depends on

None.

## Proof depends on

- [Spectral theorem for Hermitian matrices](spectral-theorem-for-hermitian-matrices.md), for a real symmetric matrix and a real orthonormal basis of eigenvectors
- [Diagonal inner products sum to the trace](../characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Related results

- `exists_unitary_hollow_of_trace_eq_zero` in `MathlibExt/LinearAlgebra/Matrix/SimultaneousUnitaryHollow.lean`: every complex square matrix with trace $0$ has zero diagonal in some unitary basis of $\mathbb C^d$. For a real symmetric matrix this basis need not be real, so the result does not give the real orthonormal basis of the statement here.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
