# Completion of measures and null-measurable sets

For any measure space $(X,\mathcal S,\mu)$, completing the measure retains its outer measure and admits as measurable every set that differs from an original measurable set by a set of outer measure zero.

## Idea

A set in the completion can be enclosed between two original measurable sets that agree almost everywhere. On the real line this is how the Borel measure is extended to the Lebesgue measurable sets. For maps into a countably generated measurable space, passing to the completion still leaves a measurable representative on the original space.

## Statements

- [Completion of a measure](completed-measure.md): the measure and its domain after completion.
- [Measurability up to a null set](null-measurable-subset.md): identifies exactly which sets the completion adds.
- [Completeness after completion](completed-measure-is-complete.md): covers all sets of outer measure zero.
- [Measurable inner representative](measurable-inner-version.md): approximates from inside by an originally measurable set.
- [Measurable outer representative](measurable-outer-version.md): approximates from outside by an originally measurable set.
- [Measurability of a map from a completed space](null-measurable-function.md): tests preimages using the completed domain.
- [Measurable representative for a countably generated target](measurable-function-version.md): replaces a map by one measurable for the original domain.

## Background

- [Measures](../measures-and-countable-additivity/measures/README.md)
- [Lebesgue measurability by approximation](../../lebesgue-measure/lebesgue-measurability/README.md)

## Sources

- Mathlib: [completion of a measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L474-L484) and [measurable representatives for countably generated targets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L374-L377).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
