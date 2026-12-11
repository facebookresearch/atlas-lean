# Integral normalization of a nonzero polynomial is monic

Let $R$ be a unital semiring, not necessarily commutative, and let $N(p)$ denote the integral normalization of $p\in R[X]$ by its leading coefficient. If $p\ne0$, the leading coefficient of $N(p)$ is $1_R$; that is, $N(p)$ is monic. The original leading coefficient need not be invertible.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), proof of Proposition 2.6, p. 28, for a monic equation for the scaled element of a field extension. Monicity for a nonzero polynomial over an arbitrary unital semiring is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.monic_integralNormalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L97 "Polynomial.monic_integralNormalization").
