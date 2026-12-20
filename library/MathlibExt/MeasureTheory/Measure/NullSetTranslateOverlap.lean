/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Overlaps of a Lebesgue-null set with its translates

If `B ⊆ ℝ` is measurable and Lebesgue-null and `μ` is a measure that is σ-finite on `B`, then for
Lebesgue-almost every `t`, `μ (B ∩ (B + t)) = 0`. The proof applies Tonelli to
`{(x, t) | x ∈ B, x - t ∈ B}` under `μ|_B ⊗ volume`, whose vertical sections are translates of
`B`.

## Main results

* `MeasureTheory.ae_measure_inter_preimage_sub_eq_zero`
-/

@[expose] public section

open MeasureTheory Set Measure Filter

namespace MeasureTheory

/-- For measurable Lebesgue-null `B` and `μ` σ-finite on `B`, for almost every `t`,
`μ (B ∩ (fun x => x - t) ⁻¹' B) = 0`. -/
theorem ae_measure_inter_preimage_sub_eq_zero {μ : Measure ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (hB_null : volume B = 0)
    [SigmaFinite (μ.restrict B)] :
    ∀ᵐ t ∂(volume : Measure ℝ), μ (B ∩ ((fun x => x - t) ⁻¹' B)) = 0 := by
  set ν := μ.restrict B
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ B ∧ p.1 - p.2 ∈ B} with hS_def
  have hS_meas : MeasurableSet S := by
    have hSeq : S = (Prod.fst ⁻¹' B) ∩ ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' B) := by
      ext p; simp [S]
    rw [hSeq]
    exact (measurable_fst hB).inter ((measurable_fst.sub measurable_snd) hB)
  have hS_sections : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    by_cases hx : x ∈ B
    · have hsec : Prod.mk x ⁻¹' S = (fun t => x - t) ⁻¹' B := by
        ext t; simp [S, hx]
      rw [hsec, (measurePreserving_sub_left volume x).measure_preimage hB.nullMeasurableSet,
        hB_null]
    · have hsec : Prod.mk x ⁻¹' S = ∅ := by
        ext t; simp [S, hx]
      rw [hsec, measure_empty]
  have hS_null : (ν.prod volume) S = 0 := by
    apply measure_prod_null_of_ae_null hS_meas
    have : ∀ x, volume (Prod.mk x ⁻¹' S) = 0 := hS_sections
    exact Eventually.of_forall this
  have hSwap_meas : MeasurableSet (Prod.swap ⁻¹' S) :=
    hS_meas.preimage measurable_swap
  have hSwap_null : (volume.prod ν) (Prod.swap ⁻¹' S) = 0 := by
    rw [← Measure.prod_swap (μ := ν) (ν := volume)]
    rw [Measure.map_apply measurable_swap hSwap_meas]
    simp only [Set.preimage_preimage, Prod.swap_swap, Set.preimage_id']
    exact hS_null
  have h_ae := measure_ae_null_of_prod_null hSwap_null
  have h_restrict : ∀ t, ν (B ∩ ((fun x => x - t) ⁻¹' B)) = μ (B ∩ ((fun x => x - t) ⁻¹' B)) := by
    intro t
    change (μ.restrict B) (B ∩ ((fun x => x - t) ⁻¹' B)) = μ (B ∩ ((fun x => x - t) ⁻¹' B))
    rw [Measure.restrict_apply (hB.inter ((measurable_sub_const t) hB))]
    congr 1
    ext x; simp
  exact h_ae.mono fun t ht => by
    have hsec : Prod.mk t ⁻¹' (Prod.swap ⁻¹' S) = B ∩ ((fun x => x - t) ⁻¹' B) := by
      ext x; simp [S]
    simp only [Pi.zero_apply] at ht
    rw [hsec] at ht
    rw [← h_restrict t]
    exact ht

end MeasureTheory
