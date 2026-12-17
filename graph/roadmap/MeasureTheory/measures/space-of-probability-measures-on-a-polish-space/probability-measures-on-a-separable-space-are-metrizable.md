# Probability measures on a separable space form a metrizable space

Let $X$ be a topological space whose topology is induced by a pseudometric and which is separable, and give $X$ a σ-algebra equal to its Borel σ-algebra. Then the set of probability measures on $X$, with the topology of convergence in distribution (the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous $f : X \to \mathbb R$), is metrizable. Mathlib defines this topology by testing against bounded continuous functions with values in $[0, \infty)$; by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, stated for a topological space with a σ-algebra containing the open sets, convergence in it along any filter is convergence of $\int f \, dp$ for every bounded continuous real $f$, so the two descriptions give the same topology.

## Sources

- Mathlib, `MeasureTheory.instMetrizableSpaceProbabilityMeasure`, in `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric`; the bridge between the two descriptions of the topology is `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, in `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`.
