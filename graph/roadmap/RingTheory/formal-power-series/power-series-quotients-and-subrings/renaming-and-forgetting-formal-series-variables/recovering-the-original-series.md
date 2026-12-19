# Forgetting extra variables after renaming recovers the series

Let $R$ be a commutative semiring and $e:S\hookrightarrow T$ an injection. Let $\rho_e$ rename $X_s$ to $Y_{e(s)}$, and let $\pi_e$ set the other $Y$-variables to zero and relabel those in the image. As $R$-algebra homomorphisms,

$$\pi_e\circ\rho_e=\mathrm{id}_{R[[X_s:s\in S]]}.$$

The identity acts on series in the original variables. The statement does not assert an identity on all series in the larger variable set.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.killCompl_comp_rename](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Rename.lean#L274 "MvPowerSeries.killCompl_comp_rename").
