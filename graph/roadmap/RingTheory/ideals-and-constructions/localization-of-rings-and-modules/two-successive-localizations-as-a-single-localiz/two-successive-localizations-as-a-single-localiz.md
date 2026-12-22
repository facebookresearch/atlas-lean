# Two successive localizations as a single localization

Let $S$ be the localization of a commutative semiring $R$ at a multiplicative submonoid $M$, with map $f:R\to S$. Let a commutative semiring $T$ localize $S$ at a submonoid $N$ of $S$, with the given structure map $R\to T$ equal to the composite through $S$. Then $T$ is a localization of $R$ at the inverse image under $f$ of the submonoid generated jointly by $N$ and $f(M)$.

## Sources

- Mathlib, [`IsLocalization.localization_localization_isLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/LocalizationLocalization.lean#L109 "IsLocalization.localization_localization_isLocalization").
