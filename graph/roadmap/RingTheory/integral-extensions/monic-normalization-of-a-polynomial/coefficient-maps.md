# Monic normalization under a coefficient map

Let $f:R\to B$ be a unital homomorphism of semirings and $p\in R[X]$. Write $f_*$ for the induced coefficientwise map on polynomials and $N$ for integral normalization in the respective coefficient semirings. If $f(\operatorname{lc}(p))\ne0$, then

$$N(f_*p)=f_*N(p).$$

Neither coefficient semiring is required to be commutative. The condition is on this particular leading coefficient; $f$ need not be injective.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.3), p. 2, for the coefficientwise homomorphism of polynomial rings, keeping the variable fixed. Compatibility with the normalization under the nonvanishing hypothesis is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.integralNormalization_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L182 "Polynomial.integralNormalization_map").
