# Multiplying the normalization by its original leading coefficient

Let $R$ be a unital semiring, not necessarily commutative, and let $N(p)$ denote the integral normalization of $p\in R[X]$ by its leading coefficient. Let $c$ be the leading coefficient of $p$ (zero if $p=0$), $C(c)$ the constant polynomial with value $c$, and $S_c(p)$ the transform $\sum_{i\in\operatorname{supp}p} a_i c^{n-i} X^i$, where $a_i$ is the coefficient at $i$ and $n$ is the natural degree of $p$ (zero for the zero polynomial). Then in $R[X]$ one has

$$N(p)\,C(c)=S_c(p).$$

The constant polynomial occurs on the right. The equality is not a division formula and does not require cancellation.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for coefficient rescaling over a commutative domain. The exact comparison with the root-scaling operator, with the constant factor on the right over a possibly noncommutative semiring, is the pinned identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.integralNormalization_mul_C_leadingCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L117 "Polynomial.integralNormalization_mul_C_leadingCoeff").
