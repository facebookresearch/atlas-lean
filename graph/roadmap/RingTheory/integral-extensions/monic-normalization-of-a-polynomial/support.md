# Normalization introduces no new coefficient positions

Let $R$ be a unital semiring, not necessarily commutative, and let $N(p)$ denote the integral normalization of $p\in R[X]$ by its leading coefficient. Write $\operatorname{supp}(p)=\{i\in\mathbb N:[X^i]p\ne0\}$. Then

$$\operatorname{supp}(N(p))\subseteq\operatorname{supp}(p).$$

This is containment, not an assertion that all lower nonzero coefficients survive.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for rescaling the coefficients in the displayed positive-degree equation over a domain. The support containment for semirings, including those with zero divisors, is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.support_integralNormalization_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L62 "Polynomial.support_integralNormalization_subset").
