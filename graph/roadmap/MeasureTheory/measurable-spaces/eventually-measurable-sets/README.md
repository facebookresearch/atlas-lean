# Eventually measurable sets

Fix a σ-algebra on $X$ and a filter on $X$ closed under countable intersections. A subset $S$ is eventually measurable if there is a measurable set $T$ such that $S$ and $T$ agree on a member of the filter.

## Idea

For a filter consisting of all supersets of a fixed subset $A$, only the trace on $A$ matters. Changing membership anywhere outside $A$ does not affect eventual measurability.

## Statements

- [Measurability up to agreement on a filter](measurability-up-to-agreement-on-a-filter.md) — `EventuallyMeasurableSet`.

## In Mathlib

- [`Mathlib/MeasureTheory/MeasurableSpace/MeasurablyGenerated`: filters whose members contain measurable filter members](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/MeasurablyGenerated.lean#L87 "Filter.IsMeasurablyGenerated")
