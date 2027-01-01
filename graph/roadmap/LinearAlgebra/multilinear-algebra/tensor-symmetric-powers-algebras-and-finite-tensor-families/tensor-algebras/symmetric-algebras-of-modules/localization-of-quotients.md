# Localizing a quotient module

Let $R$ be a commutative ring, $S$ a multiplicative submonoid of $R$, $M$ an $R$-module, and $P$ a submodule of $M$. Inside $S^{-1}M$ let $P_S$ be the submodule of fractions with a representative $p/s$ for some $p\in P$ and $s\in S$. There is a canonical $S^{-1}R$-linear isomorphism

$$
(S^{-1}M)/P_S \longrightarrow S^{-1}(M/P)
$$

sending the class of $m/1$ to $(m+P)/1$ for every $m\in M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [localizedQuotientEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Submodule.lean#L307 "localizedQuotientEquiv"), with [Submodule.localized](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Submodule.lean#L98 "Submodule.localized"), [Submodule.toLocalizedQuotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Submodule.lean#L272 "Submodule.toLocalizedQuotient") and [IsLocalizedModule.linearEquiv_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L985 "IsLocalizedModule.linearEquiv_apply").
