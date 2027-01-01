# Primes above $(X^2-1)$ for the inclusion of the square-variable polynomial subring

Over a field $k$, take the polynomial ring $B=k[X]$. The polynomials in $X^2$ with coefficients in $k$ form the subring $A=k[X^2]$. Write

$$\mathfrak p=(X^2-1)A,\qquad \mathfrak q=(X-1)B,\qquad \mathfrak q'=(X+1)B.$$

The first ideal is generated in the subring $A$, the other two in $B$. Say that a prime ideal of $B$ is *above* $\mathfrak p$ if its intersection with $A$ is $\mathfrak p$.

The ideal $\mathfrak p$ is maximal in $A$, and $\mathfrak q$ and $\mathfrak q'$ are maximal ideals of $B$ above $\mathfrak p$:

$$\mathfrak q\cap A=\mathfrak q'\cap A=\mathfrak p.$$

In $B$ the generator of $\mathfrak p$ factors as $X^2-1=(X-1)(X+1)$, and the characteristic of $k$ decides whether the two factors give different primes:

- If $\operatorname{char}(k)\ne 2$, then $\mathfrak q'$ contains $X+1$ and $\mathfrak q$ does not, so $\mathfrak q\ne\mathfrak q'$.
- If $\operatorname{char}(k)=2$, then $X+1=X-1$, so $X^2-1=(X-1)^2$ and $\mathfrak q=\mathfrak q'$. In this case $\mathfrak q$ is the only prime ideal of $B$ above $\mathfrak p$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for $A$ inside $B$.
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md), for the principal ideals of $A$ and of $B$.
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [The factor theorem for a linear polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md), for the kernels of evaluation at $1$ and at $-1$.
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md), for the maximality of the three ideals.
- [Every maximal ideal of a commutative ring is prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013: Exercise (14.6), p. 85, and its solution, p. 212, for the maximal ideal $\mathfrak p$, the primes above it and the two cases of the characteristic; Example (2.21), p. 9, for the maximality of $\mathfrak q$ and $\mathfrak q'$.
