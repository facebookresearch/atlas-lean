/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Tests for the semiadditivity of analytic capacity

Consequences of the theorem `analyticCapacitySemiadditive_holds` of the namespace
`MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted`: the inequality for three
compact sets, unions of sets of capacity zero, and instances with closed discs, whose capacity is
positive, and points, whose capacity is zero.
-/

public section

namespace MathlibExtTest.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039

open Filter Topology Metric
open scoped ENNReal NNReal
open MathlibExt.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039Wanted

/-- A set that contains the closed unit disc has capacity at least one, because `z ↦ 1 / z` is an
admissible function. -/
theorem one_le_analyticCapacity {K : Set ℂ} (hK : closedBall (0 : ℂ) 1 ⊆ K) :
    1 ≤ analyticCapacity K := by
  have hout : ∀ z ∉ K, 1 < ‖z‖ := fun z hz => by
    by_contra! h
    exact hz (hK (mem_closedBall_zero_iff.2 h))
  have hne : ∀ z ∉ K, z ≠ 0 := fun z hz h0 => by simpa [h0] using (hout z hz).trans_le' zero_le_one
  have hmem : (1 : ℂ) ∈ derivativesAtInfinity K := by
    refine ⟨fun z => z⁻¹, fun z hz => (differentiableAt_inv (hne z hz)).differentiableWithinAt,
      fun z hz => ?_, tendsto_inv₀_cobounded.mono_left (cobounded_eq_cocompact (α := ℂ)).ge, ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hout z hz).le
    · refine tendsto_const_nhds.congr' ?_
      have h0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
        filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz using hz
      filter_upwards [h0] with z hz using (mul_inv_cancel₀ hz).symm
  refine le_trans ?_ (le_iSup (fun a : derivativesAtInfinity K => (‖(a : ℂ)‖₊ : ℝ≥0∞)) ⟨1, hmem⟩)
  simp

/-- A point has capacity zero: bounded functions extend across it and are constant. -/
theorem analyticCapacity_singleton (p : ℂ) : analyticCapacity {p} = 0 := by
  refine le_antisymm (iSup_le ?_) zero_le
  rintro ⟨a, f, hf, hb, h0, ha⟩
  have hd : DifferentiableOn ℂ (Function.update f p (limUnder (𝓝[≠] p) f)) Set.univ :=
    Complex.differentiableOn_update_limUnder_of_bddAbove univ_mem
      (hf.mono fun z hz => hz.2) ⟨1, by
        rintro _ ⟨z, hz, rfl⟩
        exact hb z hz.2⟩
  have hlim : Tendsto (Function.update f p (limUnder (𝓝[≠] p) f)) (cocompact ℂ) (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [(isCompact_singleton (x := p)).compl_mem_cocompact] with z hz
    exact (Function.update_of_ne hz _ _).symm
  have hz : ∀ z, z ≠ p → f z = 0 := fun z hz => by
    have := (differentiableOn_univ.1 hd).apply_eq_of_tendsto_cocompact z hlim
    rwa [Function.update_of_ne hz] at this
  have ha0 : a = 0 := by
    refine tendsto_nhds_unique ha (tendsto_const_nhds.congr' ?_)
    filter_upwards [(isCompact_singleton (x := p)).compl_mem_cocompact] with z hz'
    simp [hz z hz']
  simp [ha0]

/-- Semiadditivity for three compact sets. -/
theorem three_sets : ∃ M : ℝ≥0, ∀ K₁ K₂ K₃ : Set ℂ, IsCompact K₁ → IsCompact K₂ → IsCompact K₃ →
    analyticCapacity (K₁ ∪ K₂ ∪ K₃) ≤
      M * (analyticCapacity K₁ + analyticCapacity K₂ + analyticCapacity K₃) := by
  obtain ⟨M, hM⟩ := analyticCapacitySemiadditive_holds
  refine ⟨M * (M + 1), fun K₁ K₂ K₃ h₁ h₂ h₃ => ?_⟩
  set a := analyticCapacity K₁ + analyticCapacity K₂
  have h : (M : ℝ≥0∞) * a + analyticCapacity K₃ ≤ (M + 1) * (a + analyticCapacity K₃) := by
    have h1 : (M : ℝ≥0∞) * a ≤ (M + 1) * a := by gcongr; exact le_self_add
    have h2 : analyticCapacity K₃ ≤ (M + 1) * analyticCapacity K₃ := by
      simpa using mul_le_mul_left (le_add_self : (1 : ℝ≥0∞) ≤ M + 1) (analyticCapacity K₃)
    exact (add_le_add h1 h2).trans_eq (mul_add _ _ _).symm
  calc analyticCapacity (K₁ ∪ K₂ ∪ K₃)
      ≤ M * (analyticCapacity (K₁ ∪ K₂) + analyticCapacity K₃) := hM _ _ (h₁.union h₂) h₃
    _ ≤ M * (M * a + analyticCapacity K₃) := by gcongr; exact hM _ _ h₁ h₂
    _ ≤ M * ((M + 1) * (a + analyticCapacity K₃)) := by gcongr
    _ = _ := by push_cast; ring

/-- The union of two compact sets of capacity zero has capacity zero. -/
theorem union_eq_zero {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (h₁' : analyticCapacity K₁ = 0) (h₂' : analyticCapacity K₂ = 0) :
    analyticCapacity (K₁ ∪ K₂) = 0 := by
  obtain ⟨M, hM⟩ := analyticCapacitySemiadditive_holds
  simpa [h₁', h₂'] using hM K₁ K₂ h₁ h₂

/-- Two distinct points: a union of removable sets is removable. -/
example : analyticCapacity ({0} ∪ {Complex.I}) = 0 :=
  union_eq_zero isCompact_singleton isCompact_singleton (analyticCapacity_singleton _)
    (analyticCapacity_singleton _)

/-- The closed unit disc and an outside point: both sides of the inequality are positive and only
the disc contributes to the right-hand side. -/
example : ∃ M : ℝ≥0, 1 ≤ analyticCapacity (closedBall (0 : ℂ) 1 ∪ {5}) ∧
    analyticCapacity (closedBall (0 : ℂ) 1 ∪ {5}) ≤
      M * analyticCapacity (closedBall (0 : ℂ) 1) := by
  obtain ⟨M, hM⟩ := analyticCapacitySemiadditive_holds
  refine ⟨M, one_le_analyticCapacity Set.subset_union_left, ?_⟩
  simpa [analyticCapacity_singleton] using
    hM _ _ (isCompact_closedBall (0 : ℂ) 1) (isCompact_singleton (x := (5 : ℂ)))

/-- Two disjoint closed discs: the capacity of their union, at least one, is controlled by the sum
of their capacities. -/
example : ∃ M : ℝ≥0,
    1 ≤ analyticCapacity (closedBall (0 : ℂ) 1 ∪ closedBall (4 : ℂ) 1) ∧
    analyticCapacity (closedBall (0 : ℂ) 1 ∪ closedBall (4 : ℂ) 1) ≤
      M * (analyticCapacity (closedBall (0 : ℂ) 1) +
        analyticCapacity (closedBall (4 : ℂ) 1)) := by
  obtain ⟨M, hM⟩ := analyticCapacitySemiadditive_holds
  exact ⟨M, one_le_analyticCapacity Set.subset_union_left,
    hM _ _ (isCompact_closedBall 0 1) (isCompact_closedBall 4 1)⟩

end MathlibExtTest.Analysis.AnalyticCapacitySemiadditivityAMR22Problem7039
