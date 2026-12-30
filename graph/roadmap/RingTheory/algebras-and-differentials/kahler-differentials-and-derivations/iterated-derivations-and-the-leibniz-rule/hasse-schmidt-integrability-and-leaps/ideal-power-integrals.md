# Extending higher derivations with coefficients in ideal powers

Let $k$ be a commutative ring, $A$ a formally smooth commutative $k$-algebra and $I$ an ideal of $A$. Let $D$ be a Hasse–Schmidt derivation of $A$ over $k$ of finite length $m\ge 1$. Suppose that $D_i(A)\subseteq I^i$ for $1\le i\le m$, where $I^i$ is the ordinary $i$-fold ideal product.

Then $D$ has an infinite integral $E$ with

$$
E_i=D_i\quad(0\le i\le m),\qquad E_i(A)\subseteq I^i\quad(i\ge 1).
$$

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Formal smoothness is equivalent to the square-zero lifting test](../../../smooth-and-formally-smooth-algebras/formal-smoothness-and-nilpotent-lifting/square-zero-lifting-test.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Sum, intersection and product of two ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md), for ideal products.

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md), for the correspondence between length-$r$ Hasse–Schmidt derivations and $k$-algebra maps $A\to A[[t]]/(t^{r+1})$ with constant term $a$, given by $a\mapsto\sum_{i=0}^rD_i(a)t^i$.
- [Truncated polynomial ring](../../../../../Algebra/polynomials/jacobian-conjecture-and-polynomial-automorphisms/truncated-polynomial-ring.md), for $A[t]/(t^{r+1})$, identified with $A[[t]]/(t^{r+1})$ through the classes of polynomials of degree at most $r$.
- [Divisibility by a power of the indeterminate](../../../../../Algebra/polynomials/denominators-of-rational-polynomials/prime-power-fixed-divisors-of-integer-polynomial/indeterminate-power-divisibility.md), for the coefficient normal form of a power series modulo $t^{r+1}$, used to compute the kernel: $f=t^{r+1}g+\operatorname{trunc}_{r+1}f$ (Mathlib, `PowerSeries.eq_X_pow_mul_shift_add_trunc`), and $t^{r+1}\mid f$ exactly when the coefficients of $t^0,\dots,t^r$ vanish (Mathlib, `PowerSeries.X_pow_dvd_iff`).
- [Degree-one generators of the Rees algebra](../../../../ideals-and-constructions/affine-dilatations/rees-degree-one-generators.md), for the $A$-subalgebra of $A[t]$ of polynomials whose coefficient of $t^n$ lies in $I^n$.
- [First isomorphism theorem for commutative rings](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/first-isomorphism-theorem-for-rings.md), for the isomorphism induced by a surjective ring map from the quotient by its kernel.
- The image of a subalgebra under an algebra map is a subalgebra (Mathlib, `Subalgebra.map`).
- A sequence of choices, each depending on the previous one, can be made by recursion (Mathlib, `Classical.choose` with `Nat.rec`).

## Expansion

- Formalize the statement.

## Sources

The extension theorem with ideal-power bounds is derived here. The conventions for [higher derivations](higher-derivations.md), [integrals](integrals-of-sequences.md) and [formal smoothness](../../../smooth-and-formally-smooth-algebras/formal-smoothness-and-nilpotent-lifting/square-zero-lifting-test.md) are those of the linked definitions.
