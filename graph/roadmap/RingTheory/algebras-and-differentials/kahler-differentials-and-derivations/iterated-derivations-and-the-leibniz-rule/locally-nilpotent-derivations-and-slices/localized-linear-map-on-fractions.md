# A localized linear map acts on numerators

Let $R$ be a commutative semiring with identity, $S\subseteq R$ a multiplicative submonoid, and $f:M\to N$ an $R$-linear map between $R$-semimodules. The induced $S^{-1}R$-linear map $S^{-1}f:S^{-1}M\to S^{-1}N$ satisfies

$$ (S^{-1}f)\left(\frac{x}{s}\right)=\frac{f(x)}{s} \qquad (x\in M,\ s\in S). $$

The submonoid $S$ may contain zero.

## Sources

- The Mathlib Community, *Mathlib* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LocalizedModule.map_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Module.lean#L305 "LocalizedModule.map_mk").
