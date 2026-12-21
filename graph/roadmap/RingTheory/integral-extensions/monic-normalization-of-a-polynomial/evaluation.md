# Evaluating the normalized polynomial at a scaled argument

Let $R$ and $B$ be unital semirings, not necessarily commutative, and let $f:R\to B$ be a unital semiring homomorphism. For $p\in R[X]$ put $c=\operatorname{lc}(p)$ and write $N(p)$ for its integral normalization. For a polynomial $q=\sum_i b_iX^i$ write $q_f(x)=\sum_i f(b_i)x^i$ for evaluation in $B$, with coefficients on the left. Assume $p$ has natural degree $d\ge1$. Suppose the elements of $f(R)$ commute pairwise and $x\in B$ commutes with $f(c)$. Then

$$N(p)_f\bigl(f(c)x\bigr)=f(c)^{d-1}p_f(x).$$

Only $f(c)$ is required to commute with $x$; the factor $f(c)^{d-1}$ is on the left of the evaluated value.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for the positive-degree calculation in fields underlying the rescaled equation. The pinned identity allows the stated commutation assumptions and does not require the evaluated value to vanish.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.integralNormalization_eval₂_leadingCoeff_mul_of_commute](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L136 "Polynomial.integralNormalization_eval₂_leadingCoeff_mul_of_commute").
