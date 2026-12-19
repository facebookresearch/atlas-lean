# The unit coefficient that permits Weierstrass division

Let $I$ be an ideal of a commutative ring $A$ with identity and let $g=\sum_{i\ge0}g_iX^i$. Reduce its coefficients modulo $I$. If the reduced series is nonzero, let $d$ be the first index whose coefficient survives; if it is zero, take $d=0$.

The series $g$ is a **Weierstrass divisor at $I$** when $g_d$ is a unit in $A$. This tests the coefficient in the original ring, not just its residue. In the zero-reduction case it tests $g_0$; for a proper ideal that condition cannot hold because all the coefficients then belong to $I$. No local or completeness hypothesis enters the definition.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L168 "PowerSeries.IsWeierstrassDivisorAt").
