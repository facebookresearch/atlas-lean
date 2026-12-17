# An irreducibility test for a polynomial linear in one variable

Let $R$ be a commutative integral domain and $A=R[X_j:j\in I]$ for any set $I$. Fix $i\in I$. Let $f,g\in A$, with $f\ne0$, and suppose neither $f$ nor $g$ involves $X_i$. Suppose also that every polynomial in $A$ dividing both $f$ and $g$ is a unit of $A$. Then

$$fX_i+g\quad\text{is irreducible in } A.$$

The common-divisor condition is on the two polynomials, not merely on the individual coefficients of each. No identity of the form $uf+vg=1$ is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.irreducible_mul_X_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L69 "MvPolynomial.irreducible_mul_X_add").
