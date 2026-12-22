# Nested integrality tests with two more points than the degree bound

Let $A$ be a Dedekind domain of Krull dimension one, not a field, and identify it with its image in $K=\operatorname{Frac}(A)$. For $P\in K[X]$ and $S\subseteq A$, write $P(S)=\{P(s):s\in S\}$. Being integer-valued on $A$ means having $P(A)\subseteq A$; the coefficients of $P$ need only lie in $K$.

There exists a sequence of finite subsets of $A$,

$$
E_0\subsetneq E_1\subsetneq E_2\subsetneq\cdots,
$$

such that for every integer $n\ge0$ one has $|E_n|=n+2$ and, for every polynomial $P\in K[X]$ of degree at most $n$,

$$
P(A)\subseteq A\quad\Longleftrightarrow\quad P(E_n)\subseteq A.
$$

Thus the same $E_n$ tests all polynomials with that degree bound. This is the $n$-universality condition of Definition 1.2, in the terminology attributed to Volkov and Petrov by Byszewski, Frączyk and Szumowicz.

## Depends on

- [Dedekind domains are the integrally closed Noetherian domains of dimension at most one](../../characterizations-of-dedekind-domains/integrally-closed-dimension-leone-iff-is.md) gives the ambient ring convention; the dimension here is exactly one.
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md) gives the dimension in "Krull dimension one".
- [Field](../../../../Algebra/rings-and-fields/field.md) gives the excluded case "not a field".
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) gives the fraction field $K=\operatorname{Frac}(A)$.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomial ring with coefficient field $K$, evaluated at elements of the subring $A$.

## Proof depends on

- [DVR localizations in a Noetherian domain](../../characterizations-of-dedekind-domains/is-discrete-valuation-ring-localization.md): the local rings at height-one primes.
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md): the residue classes modulo powers of a prime.
- [Finitely many primes contain a nonzero element](../../prime-factorization-of-fractional-ideals/finite-set-of-is-prime-and-mem.md): finitely many primes divide the differences of distinct points.
- The [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md): congruences modulo powers of finitely many primes.

## Expansion

Formalize the nested family in Byszewski–Frączyk–Szumowicz, Theorem 4.1, with the integrality test quantified over all polynomials of the indicated degree bound. A good expansion first writes the pages this needs and that do not exist yet: $n$-universality of a subset (Definition 1.2, p. 2); almost uniform distribution of a finite subset modulo an ideal (Definition 2.1, p. 5); and the local criterion of Proposition 2.3, pp. 6–7, which characterizes $n$-universality prime by prime through an $(n+1)$-point subset that may depend on the prime, together with Propositions 2.1 and 2.2 on which it rests.

## Sources

- Jakub Byszewski, Mikołaj Frączyk and Anna Szumowicz, [*Simultaneous $p$-orderings and minimizing volumes in number fields*](https://doi.org/10.1016/j.jnt.2016.09.010), *Journal of Number Theory* **173** (2017), 478–511. Locators for [arXiv:1506.02696v3](https://arxiv.org/abs/1506.02696v3): Definition 1.2, p. 2; Theorem 1.3, p. 3; Definition 2.1, p. 5, and Proposition 2.3, pp. 6–7; Theorem 4.1 and its proof, p. 14.
