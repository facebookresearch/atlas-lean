# Coefficient rescaling preserves the distinguished polynomial

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated in its $\mathfrak m$-adic topology. Write $P_s$ for the monic polynomial in the preparation of a series $s$ with nonzero reduction modulo $\mathfrak m$; all coefficients below the leading term of $P_s$ lie in $\mathfrak m$.

Let $a\in A$ and $g\in A[[X]]$. Suppose the scaled series $ag$ has nonzero image in $(A/\mathfrak m)[[X]]$. Then

$$P_{ag}=P_g.$$

The hypothesis is on the reduction of $ag$: it implies both that $g$ has nonzero reduction and that $a$ is a unit in $A$. Merely assuming $ag\ne0$ in $A[[X]]$ is not the stated condition.

## Related results

- [A coefficient unit rescales a given Weierstrass factorization](rescaling-a-given-factorization.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.weierstrassDistinguished_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L880 "PowerSeries.weierstrassDistinguished_smul").
