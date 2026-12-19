# Integral normalization preserves the degree

Let $R$ be a unital semiring, not necessarily commutative, and let $N(p)$ denote the integral normalization of $p\in R[X]$ by its leading coefficient. Then $\deg N(p)=\deg p$, with degree $-\infty$ for the zero polynomial. This uses ordinary polynomial degree, not the natural degree convention at zero.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for the unchanged degree of the monic equation in the fraction-field calculation. The pinned equality includes every polynomial over a unital semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.degree_integralNormalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L83 "Polynomial.degree_integralNormalization").
