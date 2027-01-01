/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import MathlibExt.Dynamics.Ergodic.ExtremeInvariant

/-!
# Ergodic measures from orbit frequencies

An empirical limit preserves a lower bound for an observable along a subsequence. Maximizing
its integral on the orbit closure gives an ergodic witness without assuming the initial point
is generic.
-/

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace MathlibExt.Dynamics.Ergodic

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [HasOuterApproxClosed X] {T : X → X} {s : X}

omit [CompactSpace X] in
private theorem empirical_invariant (hT : Continuous T) {μ : ProbabilityMeasure X}
    (hμ : MapClusterPt μ atTop (fun n => (empiricalMeasure T s n).toProbabilityMeasure)) :
    MeasurePreserving T μ μ := by
  refine ⟨hT.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ (g := g)
  apply tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder
  exact g.isBounded_range.subset (range_comp_subset_range ..)

omit [T2Space X] [CompactSpace X] [HasOuterApproxClosed X] in
private theorem ae_cluster_of_orbit_closure {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Continuous T) (hm : MeasurePreserving T μ μ)
    (hK : μ (closure (range fun n : ℕ => T^[n] s)) = 1) :
    ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n : ℕ => T^[n] s) := by
  have ht (n : ℕ) : ∀ᵐ x ∂μ, x ∈ closure (range fun j : ℕ => T^[n + j] s) := by
    apply (mem_ae_iff_prob_eq_one isClosed_closure.measurableSet).2
    apply le_antisymm prob_le_one
    rw [← (hm.iterate n).measure_preimage isClosed_closure.measurableSet.nullMeasurableSet, ← hK]
    apply measure_mono
    intro x hx
    apply closure_mono _ (image_closure_subset_closure_image (hT.iterate n) ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, Function.iterate_add_apply T n j s⟩
  filter_upwards [ae_all_iff.2 ht] with x hx
  refine mapClusterPt_iff_frequently.2 fun U hU => frequently_atTop.2 fun n => ?_
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := ((mem_closure_iff_frequently.1 (hx n)).and_eventually hU).exists
  exact ⟨n + j, Nat.le_add_right .., hj⟩

/-- **Ergodic witness for a frequent orbit average.** For a continuous self-map of a compact
Hausdorff Borel space with outer approximation of closed sets, if a bounded continuous real
function has orbit averages at least `c` for arbitrarily large lengths, some ergodic probability
has integral at least `c` and almost every point is a cluster point of the given forward orbit. -/
public theorem exists_ergodic_of_frequently_le_birkhoffAverage (hT : Continuous T)
    (g : X →ᵇ ℝ) {c : ℝ} (h : ∃ᶠ n in atTop, c ≤ birkhoffAverage ℝ T g (n + 1) s) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Ergodic T μ ∧ c ≤ ∫ x, g x ∂μ ∧
      ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n : ℕ => T^[n] s) := by
  choose f hf hg using frequently_atTop.1 h
  have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  let ν (n : ℕ) := (empiricalMeasure T s n).toProbabilityMeasure
  obtain ⟨η, -, hη⟩ := isCompact_univ.exists_mapClusterPt (u := ν ∘ f) (f := atTop) (by simp)
  have hi := empirical_invariant hT (hη.of_comp hf')
  obtain ⟨L, -, hL⟩ := mapClusterPt_iff_ultrafilter.1 hη
  have hc : c ≤ ∫ x, g x ∂η := by
    apply ge_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL g)
    intro n
    change c ≤ ∫ x, g x ∂empiricalMeasure T s (f n)
    rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring _ ℝ]
    exact hg n
  let K := closure (range fun n : ℕ => T^[n] s)
  have hK : (η : Measure X) K = 1 := by
    apply le_antisymm prob_le_one
    have he (n : ℕ) : (ν (f n) : Measure X) K = 1 := by
      have hm (j : ℕ) : T^[j] s ∈ K := subset_closure (mem_range_self j)
      have hKm : MeasurableSet K := isClosed_closure.measurableSet
      rw [← prob_compl_eq_zero_iff hKm, ← measureReal_eq_zero_iff,
        ← integral_indicator_one hKm.compl]
      simp [ν, integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage, birkhoffSum,
        indicator_of_notMem, hm]
    have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL
      (show IsClosed K from isClosed_closure)
    simpa only [Function.comp_apply, he, limsup_const] using hu
  have hη' : (η : Measure X) ∈ invariantProbabilityMeasures (fun _ : Unit => T) :=
    ⟨fun _ => hi, inferInstance⟩
  obtain ⟨μ, hμ, hm, hmax⟩ := exists_isExtremeInvariant_forall_integral_le
    (fun _ => hT) isClosed_closure.isCompact hη' hK g
  have := hμ.isProbabilityMeasure
  refine ⟨μ, this, Ergodic.of_mem_extremePoints ?_, hc.trans (hmax _ hη' hK),
    ae_cluster_of_orbit_closure hT (hμ.measurePreserving ()) hm⟩
  simpa only [IsExtremeInvariant, invariantProbabilityMeasures, forall_const] using hμ

end MathlibExt.Dynamics.Ergodic
