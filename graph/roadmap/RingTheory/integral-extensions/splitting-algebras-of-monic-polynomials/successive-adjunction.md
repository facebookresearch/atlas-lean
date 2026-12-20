# The splitting algebra by successive adjunction of roots

Let $f\in A[T]$ be monic of degree $n\geq1$ over a commutative ring $A$ with identity. Start with $A_n=A$ and $f_n=f$. Descending from $i=n$ to $1$, put

$$A_{i-1}=A_i[Z]/(f_i(Z)),\qquad u_i=Z\bmod(f_i(Z)).$$

In $A_{i-1}[T]$, divide the image of $f_i(T)$ by $T-u_i$ to obtain the residual monic polynomial $f_{i-1}(T)$. The final algebra $A_0$ is canonically isomorphic to the splitting algebra of $f$ over $A$, with the resulting $u_i$ corresponding to the labeled universal roots $\tau_i$. Each step splits off one linear factor of the *remaining* polynomial.

## Depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [Maps out of the splitting algebra classify complete ordered factorizations](splitting-algebra-maps-and-ordered-roots.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](splitting-algebra-maps-and-ordered-roots.md)
- [Uniqueness with the universal roots fixed in order](uniqueness.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [When adjoining a root of a monic polynomial gives a nonzero ring](nonzero-root-adjunction.md)
- [The residue class of the variable is a root](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/residue-class-is-a-root.md) — the evaluation identity over commutative rings in the remarks.
- [The factor theorem for a linear polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../../Algebra/polynomials/univariate-polynomial-arithmetic/monic-division-uniqueness.md)
- [Evaluating polynomial classes at a prescribed root](evaluating-polynomial-classes.md)
- [Maps from a root adjunction are determined by the coefficients and the root](maps-from-a-root-adjunction.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.7, pp. 4–5, for the descending construction and its universal property.
