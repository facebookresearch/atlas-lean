# Monic normalization by the leading coefficient

Let $R$ be a unital semiring, not necessarily commutative. Write $X$ for the central indeterminate of $R[X]$. Define the **integral normalization** $N(p)$ of $p\in R[X]$ as follows. Set $N(0)=0$. For $p\ne0$ let $d=\deg p$, let $a_i$ be its coefficient at $X^i$, and put $c=a_d$. Then

$$ N(p)=X^d+\sum_{0\le i<d} a_i\,c^{d-1-i}X^i. $$

The power of $c$ multiplies $a_i$ on its right. When $d=0$, the sum has no terms.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, for the positive-degree domain calculation: after a monic equation over the fraction field is cleared of denominators, the scaled root again has a monic equation. The pinned definition works directly in a semiring, without division, and also defines the zero and constant cases.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.integralNormalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IntegralNormalization.lean#L41 "Polynomial.integralNormalization").
