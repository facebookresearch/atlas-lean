# One digit of a simple-root lift over the p-adic integers

Let $p$ be prime, $f\in\mathbb Z_p[T]$, and $n\ge1$. Choose $a\in\mathbb Z_p$ with $f(a)\equiv0\pmod{p^n}$ and $f'(a)\not\equiv0\pmod p$. A correction $a+p^n t$, with $t\in\mathbb Z_p$, is a root modulo $p^{n+1}$ exactly when

$$
f'(a)t\equiv -f(a)/p^n\pmod p.
$$

The quotient on the right belongs to $\mathbb Z_p$. The congruence determines the class of $t$ modulo $p$ uniquely, hence determines the lift of $a$ modulo $p^{n+1}$ uniquely.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Reduction of a p-adic integer modulo a prime power](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md)

## Proof depends on

- [The correction equation for a p-adic simple root](correction-in-the-residue-field.md)
- [Prime moduli characterize integer residue fields and domains](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/integer-residue-fields-and-domains.md)
- [Ring homomorphisms into integer residue rings are surjective](surjectivity-onto-integer-residues.md)
- [Kernel of reduction of p-adic integers modulo a prime power](kernel-of-prime-power-reduction.md)
- [Compatibility of reductions of p-adic integers](compatible-prime-power-reductions.md)
- [Cancelling a common left factor in divisibility](cancel-a-common-left-factor.md)

## Related results

- [One-step Hensel root count](../../../NumberTheory/p-adic-numbers/roots-of-p-adic-polynomials/card-hensel-lift-digits.md), for integer polynomials, including the singular case.

## Sources

- Keith Conrad, [*Hensel’s Lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), expository notes, PDF dated 29 March 2026, §2, proof of Theorem 2.1, p. 2, the parametrization before (2.1) and (2.4) with the following paragraph for the criterion and solvability; Remark 2.3, p. 3, for uniqueness of the digit and the lifted class.
