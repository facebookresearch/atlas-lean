# Polynomial rings in finitely many variables over a field are unique factorization domains

Let $k$ be a field and $n \ge 0$ an integer. Then the polynomial ring $k[X_1, \dots, X_n]$ is a unique factorization domain. For $n = 0$ this ring is $k$ itself.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [The polynomial ring over a unique factorization domain is a unique factorization domain](polynomial-ring-over-a-ufd-is-a-ufd.md)

## Remarks

- Mathlib proves that the polynomial ring in any set of variables over a commutative ring that is a unique factorization monoid, in Mathlib's sense, is again a unique factorization monoid ([MvPolynomial.uniqueFactorizationMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniqueFactorization.lean#L128 "MvPolynomial.uniqueFactorizationMonoid")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Theorem 4.10, pp. 17–18.
- The Stacks Project Authors, *The Stacks Project*, Section 10.120 (Factorization, Tag 034O), Lemma 10.120.10, Tag 0BC1, https://stacks.math.columbia.edu/tag/0BC1, second sentence; read 10 December 2026, when the tag's history recorded the statement as created on 27 May 2015.
