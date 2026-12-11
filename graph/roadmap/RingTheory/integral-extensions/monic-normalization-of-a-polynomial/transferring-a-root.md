# Transferring a root to the normalized polynomial

Let $R$ and $B$ be unital semirings, not necessarily commutative, and let $f:R\to B$ be a unital semiring homomorphism. For $p\in R[X]$ put $c=\operatorname{lc}(p)$ and write $N(p)$ for its integral normalization. For a polynomial $q=\sum_i b_iX^i$ write $q_f(x)=\sum_i f(b_i)x^i$ for evaluation in $B$, with coefficients on the left. Suppose that $f(r)=0$ implies $r=0$ for every $r\in R$, and the elements of $f(R)$ commute pairwise. If $z\in B$ satisfies $p_f(z)=0$ and commutes with $f(c)$, then

$$N(p)_f\bigl(f(c)z\bigr)=0.$$

There is no positive-degree hypothesis. The assumption on $f$ is that it reflects zero, not that every pair of distinct elements has distinct images.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), proof of Proposition 2.6, p. 28, for the root of a positive-degree equation in a field, after rescaling. The pinned result is stated with zero reflection and commutation hypotheses over semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.integralNormalization_eval₂_eq_zero_of_commute](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L159 "Polynomial.integralNormalization_eval₂_eq_zero_of_commute").
