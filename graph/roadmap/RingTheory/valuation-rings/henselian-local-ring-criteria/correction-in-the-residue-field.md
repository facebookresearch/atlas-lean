# The correction equation for a p-adic simple root

Let $p$ be prime, $n\ge1$ an integer, $f\in\mathbb Z_p[T]$ and $a,t\in\mathbb Z_p$. Write $f'$ for the formal derivative. Suppose $p^n\mid f(a)$ and $p\nmid f'(a)$. With $q=f(a)/p^n\in\mathbb Z_p$ and bars denoting reduction modulo $p$,

$$
f(a+p^n t)\equiv0\pmod{p^{n+1}}
\quad\Longleftrightarrow\quad
\overline{f'(a)}\,\bar t=-\bar q\quad\text{in }\mathbb Z/p\mathbb Z.
$$

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Reduction of a p-adic integer modulo a prime power](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [The linear term at the next p-adic precision](linear-term-at-the-next-precision.md)
- [Cancelling a common left factor in divisibility](cancel-a-common-left-factor.md)
- [Kernel of reduction of p-adic integers modulo a prime power](kernel-of-prime-power-reduction.md)

## Sources

- Keith Conrad, [*Hensel’s Lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), expository notes, PDF dated 29 March 2026, §2, proof of Theorem 2.1, p. 2, (2.3)–(2.4) and the sentence after (2.4) for the integral quotient. The current approximation is the point of evaluation of the derivative as in (2.3).
