/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homeomorph.TransferInstance
import Mathlib.Topology.MetricSpace.TransferInstance

/-!
# Which sets and measurable spaces admit compact metrics?

For an uncountable set admitting a compact metric the only possible size is the continuum. For a
specified σ-algebra, standard Borelness is the exact condition. Transporting a metric along an
equivalence carries the topology with it; when the equivalence is Borel in both directions, the
specified σ-algebra is retained even though the topology need not be.
-/

public section

open Set Filter Topology TopologicalSpace MeasureTheory Cardinal
open scoped Cardinal

namespace Metric

private theorem compact_model {X : Type*} (h : Countable X ∨ #X = 𝔠) :
    ∃ (K : Type) (d : MetricSpace K), @CompactSpace K d.toUniformSpace.toTopologicalSpace ∧
      Nonempty (X ≃ K) := by
  rcases h with hc | hcard
  · rcases finite_or_infinite X with hf | hi
    · let K := Fin (Nat.card X)
      exact ⟨K, metrizableSpaceMetric K, inferInstanceAs (CompactSpace (Fin (Nat.card X))),
        ⟨Finite.equivFin X⟩⟩
    · let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
      let s : Set ℝ := insert 0 (range u)
      have hu : Function.Injective u := by
        intro n k he
        have he' : (n : ℝ) + 1 = (k : ℝ) + 1 := by simpa [u, one_div] using he
        exact_mod_cast (add_right_cancel he')
      have hs : IsCompact s :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
      have : Countable s := countable_coe_iff.mpr (countable_insert.mpr (countable_range u))
      have : Infinite s := infinite_coe_iff.mpr
        ((infinite_range_of_injective hu).mono (subset_insert 0 (range u)))
      exact ⟨s, inferInstance, isCompact_iff_compactSpace.mp hs, nonempty_equiv_of_countable⟩
  · refine ⟨unitInterval, inferInstance, inferInstance, Cardinal.lift_mk_eq'.mp ?_⟩
    simp [hcard, Cardinal.mk_unitInterval]

private theorem sizes_of_standard_borel (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    Countable X ∨ #X = 𝔠 := by
  by_cases hc : Countable X
  · exact Or.inl hc
  · have e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hc not_countable
    have h := Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
    exact Or.inr (by simpa [Cardinal.mk_real] using h)

private theorem transported_compact {X K : Type*} [MetricSpace K] [CompactSpace K] (e : X ≃ K) :
    @CompactSpace X e.metricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : TopologicalSpace X := e.topologicalSpace
  exact e.homeomorph.symm.compactSpace

/-- **Cardinality criterion for a compact metric on a set.**
A set $X$ can be given a metric for which the entire space is compact if and only if $X$ is
countable (including finite or empty) or has cardinality $2^{\aleph_0}$. No topology on $X$
is prescribed.

Source: A compact metric on the underlying real line is requested in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.9, p. 286, https://www.jirka.org/ra/.
The classification of underlying cardinalities is derived here. -/
theorem exists_compact_metric_iff_cardinality (X : Type*) :
    (∃ d : MetricSpace X, @CompactSpace X d.toUniformSpace.toTopologicalSpace) ↔
      Countable X ∨ #X = 𝔠 := by
  constructor
  · rintro ⟨d, hc⟩
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have : PolishSpace X := inferInstance
    exact sizes_of_standard_borel X
  · intro h
    obtain ⟨K, d, hc, ⟨e⟩⟩ := compact_model h
    exact ⟨e.metricSpace, transported_compact e⟩

/-- **Compact metric realization of a specified Borel σ-algebra.**
A measurable space is standard Borel exactly when there is a compact metric on its underlying
set whose Borel σ-algebra equals the given σ-algebra. The equivalence concerns equality of
measurable sets, not equality of any previously chosen topology.

Source: The compact metric requested in Jiří Lebl, *Basic Analysis I*, v6.3, §7.4,
Exercise 7.4.9, p. 286, https://www.jirka.org/ra/, has no prescribed measurable structure.
The standard Borel criterion is derived here using the Borel isomorphism theorem. -/
theorem exists_compact_metric_iff_standardBorel (X : Type*) [m : MeasurableSpace X] :
    (∃ d : MetricSpace X, @CompactSpace X d.toUniformSpace.toTopologicalSpace ∧
      @borel X d.toUniformSpace.toTopologicalSpace = m) ↔ StandardBorelSpace X := by
  constructor
  · rintro ⟨d, hc, he⟩
    exact ⟨⟨d.toUniformSpace.toTopologicalSpace, ⟨he.symm⟩, inferInstance⟩⟩
  · intro hs
    obtain ⟨K, d, hc, ⟨e⟩⟩ := compact_model (sizes_of_standard_borel X)
    let _ : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    have : PolishSpace K := inferInstance
    let E := PolishSpace.Equiv.measurableEquiv e
    refine ⟨E.toEquiv.metricSpace, transported_compact E.toEquiv, ?_⟩
    change @borel X (TopologicalSpace.induced E inferInstance) = m
    exact borel_comap.trans E.measurableEmbedding.comap_eq

/-- **A compact metric on the reals with their usual Borel sets.**
The underlying set $\mathbb R$ admits a compact metric with precisely the usual Borel sets.
Its metric topology is different from the ordinary real topology.

Source: Existence of a compact metric on $\mathbb R$ is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.9, p. 286, https://www.jirka.org/ra/.
Preservation of the Borel sets and the explicit distinction of topologies are derived here. -/
theorem exists_compact_metric_real_same_borel :
    let t := (inferInstance : TopologicalSpace ℝ)
    ∃ d : MetricSpace ℝ, @CompactSpace ℝ d.toUniformSpace.toTopologicalSpace ∧
      @borel ℝ d.toUniformSpace.toTopologicalSpace = @borel ℝ t ∧
      d.toUniformSpace.toTopologicalSpace ≠ t := by
  let t := (inferInstance : TopologicalSpace ℝ)
  obtain ⟨d, hc, he⟩ := (exists_compact_metric_iff_standardBorel ℝ).2 inferInstance
  refine ⟨d, hc, he, ?_⟩
  intro ht
  change d.toUniformSpace.toTopologicalSpace = t at ht
  have ho : @CompactSpace ℝ t := by rw [← ht]; exact hc
  exact (@not_compactSpace_iff ℝ t).2 (inferInstanceAs (@NoncompactSpace ℝ t)) ho

end Metric
