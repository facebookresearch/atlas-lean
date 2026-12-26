# A coefficient unit rescales a given Weierstrass factorization

Let $A$ be a commutative ring with identity, $I$ any ideal, and $g=Pu$ a Weierstrass factorization at $I$: $P\in A[X]$ is monic with all lower coefficients in $I$, and $u\in A[[X]]$ is invertible. For any unit $a\in A$, the pair $(P,au)$ is a Weierstrass factorization of $ag$ at the same ideal:

$$ag=P(au).$$

Here $a$ acts as a constant series. The polynomial stays monic because the scalar is put in the unit factor, not in $P$. The assertion needs neither a local ring nor completeness.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassFactorizationAt.smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L700 "PowerSeries.IsWeierstrassFactorizationAt.smul").
