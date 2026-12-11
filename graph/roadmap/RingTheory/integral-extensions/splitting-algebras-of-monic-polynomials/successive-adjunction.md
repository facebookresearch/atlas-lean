# The splitting algebra by successive adjunction of roots

Let $f\in A[T]$ be monic of degree $n\geq1$ over a commutative ring $A$ with identity. Start with $A_n=A$ and $f_n=f$. Descending from $i=n$ to $1$, put

$$A_{i-1}=A_i[Z]/(f_i(Z)),\qquad u_i=Z\bmod(f_i(Z)).$$

In $A_{i-1}[T]$, divide the image of $f_i(T)$ by $T-u_i$ to obtain the residual monic polynomial $f_{i-1}(T)$. The final algebra $A_0$ is canonically isomorphic to the splitting algebra of $f$ over $A$, with the resulting $u_i$ corresponding to the labeled universal roots $\tau_i$. Each step splits off one linear factor of the *remaining* polynomial.

## Depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [Maps out of the splitting algebra classify complete ordered factorizations](ordered-factorizations.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](ordered-factorizations.md)
- [Uniqueness with the universal roots fixed in order](uniqueness.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Expansion

Use root adjunction for a monic polynomial, exact division by the corresponding linear factor, and extension of a map one stage at a time for a given complete ordered factorization.

## Related results

- [Maps from the universal ring classify ordered factorizations](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/maps-and-factorizations.md)
- [The universal factorization ring for a fixed monic polynomial](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/factorization-ring.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.7, pp. 4–5, for the descending construction and its universal property.
