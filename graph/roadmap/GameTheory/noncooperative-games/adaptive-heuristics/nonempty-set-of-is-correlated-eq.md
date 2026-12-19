# Correlated equilibria exist

**Correlated equilibria exist** in every finite game with nonempty action sets: by Nash's
theorem there is a mixed Nash equilibrium (`PriceOfAnarchy.mixedNashEquilibria_nonempty`), and
mixed Nash equilibria are correlated equilibria
(`PriceOfAnarchy.mixedNashEquilibria_subset_correlatedEquilibria`). So the conclusion of
`regretMatching_tendsto_correlatedEq` is not trivially true, as it would be for an empty set
(whose `Metric.infDist` is `0`). This says nothing about whether a process satisfying its
conditional-law hypothesis exists.
