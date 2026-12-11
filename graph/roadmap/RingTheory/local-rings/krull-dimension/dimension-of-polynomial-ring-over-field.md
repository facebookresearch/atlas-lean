# A polynomial ring in n variables over a field has dimension n

Let $K$ be a field, let $n \ge 0$ be an integer and let $K[x_1, \dots, x_n]$ be the polynomial ring in $n$ variables over $K$. Then:

1. the Krull dimension of $K[x_1, \dots, x_n]$ is $n$;
2. every maximal chain of prime ideals of $K[x_1, \dots, x_n]$ has length $n$, where a chain $\mathfrak p_0 \subsetneq \cdots \subsetneq \mathfrak p_m$ of prime ideals is maximal when no prime ideal can be added to it to form a longer chain.

## Expansion

Statement prerequisites:

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

Proof prerequisites:

- [A Noetherian integral domain is a unique factorization domain if and only if every height-one prime ideal is principal](../../factorization-domains/noetherian-domain-ufd-iff-height-one-primes-principal.md)
- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)

## Sources

- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Proposition 11.9 (Dimension of polynomial rings) and its proof, with Remark 11.4 for maximal chains.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, September 1, 2013, Theorem (15.13), p. 92, <https://web.mit.edu/18.705/www/13Ed.pdf>.
