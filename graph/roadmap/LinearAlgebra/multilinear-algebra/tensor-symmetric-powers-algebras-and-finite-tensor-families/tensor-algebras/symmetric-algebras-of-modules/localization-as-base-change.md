# Module localization as a change of scalars

Let $R$ be a commutative semiring, $S$ a multiplicative submonoid of $R$, and $A$ a commutative $R$-algebra presenting the localization of $R$ at $S$. Let $M$ be an $R$-semimodule and $N$ an $A$-semimodule with its restricted $R$-action. An $R$-linear map $f:M\to N$ presents $N$ as the localization of $M$ at $S$ if and only if the map

$$
A\otimes_R M\longrightarrow N,\qquad a\otimes m\longmapsto a f(m)
$$

is bijective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isLocalizedModule_iff_isBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/BaseChange.lean#L52 "isLocalizedModule_iff_isBaseChange"), with [IsBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsTensorProduct.lean#L323 "IsBaseChange") and [IsTensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsTensorProduct.lean#L53 "IsTensorProduct").
