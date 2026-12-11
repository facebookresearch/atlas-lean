# Multiplying Weierstrass factorizations at the same ideal

Let $I$ be an ideal of a commutative ring $A$ with identity. Suppose $g=Pu$ and $h=Qv$ in $A[[X]]$, where $P,Q\in A[X]$ are distinguished at $I$ (monic, with every coefficient below the leading term in $I$), and $u,v$ are units in $A[[X]]$. Then

$$gh=(PQ)(uv)$$

is a Weierstrass factorization at $I$: $PQ$ is distinguished at $I$ and $uv$ is a unit. Polynomials are viewed as formal series in these equations. This starts with two given factorizations; it does not require $I$ to be proper or $A$ to be local or complete.

## Related results

- [Polynomials distinguished at an ideal](../distinguished-polynomial.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassFactorizationAt.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L695 "PowerSeries.IsWeierstrassFactorizationAt.mul").
