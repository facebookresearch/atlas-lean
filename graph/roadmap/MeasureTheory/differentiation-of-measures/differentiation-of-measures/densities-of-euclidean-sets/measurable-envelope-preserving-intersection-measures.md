# A measurable envelope preserving intersection measures

Let $n\ge 1$ be an integer and $A\subseteq\mathbb R^n$ any set. Write $m$ for Lebesgue measure and $m^*$ for Lebesgue outer measure. There is a Lebesgue measurable set $H\supseteq A$ such that for every Lebesgue measurable $F\subseteq\mathbb R^n$,

$$
m(H\cap F)=m^*(A\cap F).
$$

Such an $H$ is called a measurable envelope of $A$. No finiteness assumption on $m^*(A)$ is required.

## Depends on

- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)

## Proof depends on

- [Completion of a measure](../../../measures/completion-of-measures-and-null-measurable-sets/completed-measure.md): take $\mu$ to be completed Euclidean volume. Its measurable sets include every Lebesgue measurable test set $F$, and its outer measure is unchanged.
- [σ-finite measure](../../../measures/measures-and-countable-additivity/measures/sigma-finite.md): the countable cover by balls of integer radius gives σ-finiteness, hence s-finiteness. Use $H=$ `toMeasurable μ A` and apply `measure_toMeasurable_inter_of_sfinite` to $F$ and $A$, with no finiteness assumption on $A$.

## Sources

- D. H. Fremlin, *Measure Theory*, vol. 1, chapter 13 (PDF of 1 May 2025), [Proposition 132C, 132D and Lemma 132E(a)–(f), pp. 5–6](https://www1.essex.ac.uk/maths/people/fremlin/chap13.pdf#page=5). Proposition 132C identifies the induced outer measure with Lebesgue outer measure; 132E(f) treats arbitrary subsets of Euclidean space.
- Mathlib, [`MeasureTheory.toMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean#L328-L354) for the measurable superset, and [`MeasureTheory.Measure.measure_toMeasurable_inter_of_sfinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L467-L473) for the intersection identity. See also [σ-finiteness implies s-finiteness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L198-L202) and [`MeasureTheory.Measure.completion_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L487-L492).
