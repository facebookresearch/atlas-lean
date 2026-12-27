# Coefficient rescaling multiplies the unit series

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated for the $\mathfrak m$-adic topology. For a series $s$ with nonzero reduction modulo $\mathfrak m$, write $s=P_sU_s$ for its Weierstrass preparation, where $P_s$ is monic with all lower coefficients in $\mathfrak m$ and $U_s$ is a unit of $A[[X]]$.

Take $a\in A$ and $g\in A[[X]]$ such that the coefficientwise reduction of $ag$ in $(A/\mathfrak m)[[X]]$ is nonzero. Then

$$U_{ag}=aU_g.$$

This is equality of series: each coefficient of the unit factor is multiplied by the scalar $a$. The multiplier is an element of the coefficient ring, not an arbitrary power series.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.weierstrassUnit_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L890 "PowerSeries.weierstrassUnit_smul").
