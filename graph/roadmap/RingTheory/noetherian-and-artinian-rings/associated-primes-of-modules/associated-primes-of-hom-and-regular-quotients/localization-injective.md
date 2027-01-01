# Localization preserves injective linear maps

Let $S$ be a multiplicative submonoid of a commutative semiring $R$ with identity. If $f:M\to N$ is an injective $R$-linear map of $R$-semimodules, then the $S^{-1}R$-linear map

$$
S^{-1}M\longrightarrow S^{-1}N,\qquad m/s\longmapsto f(m)/s
$$

is injective. There is no finiteness condition on either semimodule.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (12.9.1), p. 73, and the first proof of Theorem (12.20), p. 75, for modules over commutative rings.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for semimodules: [LocalizedModule.map, LocalizedModule.map_mk and LocalizedModule.map_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Module.lean#L293-L317).
