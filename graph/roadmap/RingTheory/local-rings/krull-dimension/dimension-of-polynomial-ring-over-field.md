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

## Remarks

- Mathlib states the dimension of a polynomial ring in finitely many variables over a commutative Noetherian ring, $\dim R[x_i : i \in \iota] = \dim R + |\iota|$ for a finite index set $\iota$: [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L121 "MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite"); a field has dimension $0$ by [ringKrullDim_eq_zero_of_field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Field.lean#L24 "ringKrullDim_eq_zero_of_field").
- For a finitely generated domain over a field, Altman–Kleiman (15.13) compute its dimension as the transcendence degree of its field of fractions. For the formulation using the algebra itself, see [Krull dimension equals transcendence degree](../units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md).

## Sources

- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Proposition 11.9 (Dimension of polynomial rings) and its proof, with Remark 11.4 for maximal chains.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, September 1, 2013, Theorem (15.13), p. 92, <https://web.mit.edu/18.705/www/13Ed.pdf>.
