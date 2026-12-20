# Tensor products over the original and localized semirings

Let $R$ be a commutative semiring, $S$ a multiplicative submonoid of $R$, and $A$ a commutative $R$-algebra presenting the localization of $R$ at $S$. Let $M$ and $N$ be $A$-semimodules whose $R$-actions are the restrictions of their $A$-actions. There is an $A$-linear isomorphism

$$
M\otimes_A N \longrightarrow M\otimes_R N,\qquad
m\otimes_A n \longmapsto m\otimes_R n.
$$

On the right, $A$ acts on the first factor. Neither semimodule needs to be given as the localization of a specified $R$-semimodule.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.moduleTensorEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/BaseChange.lean#L132 "IsLocalization.moduleTensorEquiv"), using [TensorProduct.equivOfCompatibleSMul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L342 "TensorProduct.equivOfCompatibleSMul").
