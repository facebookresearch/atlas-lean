# The Gauss upper bound for a product of formal series

Let $R$ be a unital semiring and $S$ a set of variables with nonnegative real weights $c(s)$. Assume $v:R\to\mathbb R$ is nonnegative, $v(0)=0$, and for all $a,b\in R$,

$$
 v(a+b)\le\max\{v(a),v(b)\},\qquad v(ab)\le v(a)v(b).
$$

For a series $h$ let $G(h)=\sup_t v(h_t)c^t$, where $h_t$ is its coefficient at the finite-support exponent $t$ and $c^t$ is the product of $c(s)^{t(s)}$ over its support. The real supremum is assigned $0$ for an unbounded family. If $f$ and $g$ separately have bounded weighted coefficients, then $G(fg)\le G(f)G(g)$. No attaining exponent is required for either factor.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), Lemma 1(c), p. 2, including the upper bound in the unit-radius Tate algebra. The coefficient absolute value there is multiplicative; the formal upper bound only needs submultiplicativity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.gaussNorm_mul_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L137 "MvPowerSeries.gaussNorm_mul_le").
