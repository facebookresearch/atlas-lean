# The unit series of a product

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated in the $\mathfrak m$-adic topology. For a series $s$ that is nonzero after coefficientwise reduction modulo $\mathfrak m$, write $U_s$ for the invertible series in its preparation $s=P_s U_s$, where $P_s$ is monic with every lower coefficient in $\mathfrak m$.

If the image of $gh$ in $(A/\mathfrak m)[[X]]$ is nonzero, the canonical unit factors satisfy

$$U_{gh}=U_gU_h\quad\text{in }A[[X]].$$

The equality is for the full unit series, not just their constant coefficients; neither $g$ nor $h$ is required to be a unit.

## Related results

- [Uniqueness of prepared factors over a separated local ring](../preparation-uniqueness.md)

## Sources

- Jesse Elliott, [*Factoring formal power series over principal ideal domains*](https://arxiv.org/pdf/1107.4860v4), arXiv:1107.4860v4, Lemma 7.3(1), pp. 19–20, for the product identity when $R$ is a domain embedded in its domain completion at a prime ideal and the product of the two series from $R[[X]]$ is distinguished in that completion. The complete local ring statement here is proved in Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.weierstrassUnit_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L868 "PowerSeries.weierstrassUnit_mul").
