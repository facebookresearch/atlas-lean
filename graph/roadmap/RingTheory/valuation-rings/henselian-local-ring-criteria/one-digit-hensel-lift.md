# One digit of a simple-root lift over the p-adic integers

Let $p$ be prime, $f\in\mathbb Z_p[T]$, and $n\ge1$. Choose $a\in\mathbb Z_p$ with $f(a)\equiv0\pmod{p^n}$ and $f'(a)\not\equiv0\pmod p$. A correction $a+p^n t$, with $t\in\mathbb Z_p$, is a root modulo $p^{n+1}$ exactly when

$$
f'(a)t\equiv -f(a)/p^n\pmod p.
$$

The quotient on the right belongs to $\mathbb Z_p$. The congruence determines the class of $t$ modulo $p$ uniquely, hence determines the lift of $a$ modulo $p^{n+1}$ uniquely.

## Depends on

- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [First-order Taylor expansion of a polynomial](../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/exists-unique-taylor-remainder.md)
- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Expansion

The finite-level calculation uses reduction of the $p$-adic integers modulo successive powers of $p$ and its residue field, as in Conrad, §2, equation (2.4).

## Sources

- Keith Conrad, [*Hensel’s Lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), PDF dated March 29, 2026, §2, proof of Theorem 2.1, equations (2.2)–(2.4), p. 2, for the correction congruence; Remark 2.3, p. 3, for uniqueness modulo the indicated powers of the prime.
