# When a polynomial is irreducible as a formal power series

Let $R$ be a principal ideal domain, and view $f\in R[X]$ as an element of $R[[X]]$. Write $f_i$ for its coefficient of $X^i$. Then $f$ is irreducible in $R[[X]]$ if and only if one of the following holds:

1. $f_0=0$ and $f_1$ is a unit of $R$.
2. There exist a prime element $\pi\in R$, an integer $m\ge1$ and a unit $u\in R^\times$ with $f_0=u\pi^m$, such that the following factorization test holds. Put $S=\varprojlim_{j\ge1}R/(\pi^j)$, the $\pi$-adic completion of $R$. For **every** factorization $f=gh$ in $S[X]$, at least one of $g(0),h(0)$ is a unit of $S$.

The test is on the constant terms of factors over the completion, not on whether one of the polynomial factors is constant.

## Depends on

- [Principal ideal ring and principal ideal domain](../../../factorization-domains/principal-ideal-ring.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Adically complete modules](../../../local-rings/adic-and-derived-completion/adic-completion/adically-complete-module.md), for the inverse limit defining the coefficient completion.

## Proof depends on

- [Testing a series and describing its principal quotient over a PID](series-input.md)
- If the constant term vanishes, remove one factor of $X$ and use that a series is a unit precisely when its constant term is a unit. For a nonzero constant term Elliott first uses Corollary 2.3(2) to reduce to a prime power up to a unit (v4, pp. 4–5, 11).
- In the proof of Theorem 1.1 (v4, p. 11), Elliott separates the common power of $\pi$ in the coefficients and prepares the remaining polynomial. Lemma 3.5(1) makes its unit-series factor a polynomial over $S$; Lemma 3.10 shows that monic factors of the prepared polynomial are again distinguished at $\pi S$. Theorem 1.4 then detects exactly when a factorization has both constant terms in $\pi S$.

## Expansion

Formalize Elliott’s polynomial-input criterion for irreducibility in the series ring (v4, Theorem 1.1, pp. 1–2; proof p. 11).

## Related results

- [Formal Weierstrass preparation over a complete local ring](../../formal-weierstrass-preparation/preparation.md)
- [Polynomial and formal power series quotients by a distinguished polynomial](../../formal-weierstrass-preparation/quotient.md)

## Sources

- Jesse Elliott, [*Factoring formal power series over principal ideal domains*](https://doi.org/10.1090/S0002-9947-2014-05903-5), *Transactions of the American Mathematical Society* 366 (2014), no. 8, 3997–4019. Read as [arXiv:1107.4860v4](https://arxiv.org/abs/1107.4860v4); locators refer to that version: Theorem 1.1, pp. 1–2; Corollary 2.3(2), pp. 4–5; Lemma 3.5(1), p. 8, Lemma 3.10 and proof of Theorem 1.1, pp. 10–11.
