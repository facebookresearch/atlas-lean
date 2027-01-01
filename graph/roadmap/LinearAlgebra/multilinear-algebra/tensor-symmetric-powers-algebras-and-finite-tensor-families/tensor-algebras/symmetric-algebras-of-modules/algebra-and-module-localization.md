# Recognizing an algebra localization on the underlying module

Let $R$, $B$ and $C$ be commutative semirings with structure maps $R\to B$, $B\to C$ and $R\to C$, the last equal to the composite of the first two. Let $S$ be a multiplicative submonoid of $R$, and write $S_B$ for its image in $B$.

The map $B\to C$, viewed as an $R$-linear map, exhibits $C$ as the localization of the $R$-semimodule $B$ at $S$ if and only if the same map exhibits $C$ as the localization of the semiring $B$ at $S_B$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isLocalizedModule_iff_isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/IsLocalization.lean#L27 "isLocalizedModule_iff_isLocalization").
