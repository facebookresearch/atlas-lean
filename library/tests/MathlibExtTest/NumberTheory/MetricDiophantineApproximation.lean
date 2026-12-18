/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MetricDiophantineApproximation

/-!
# Tests for metric Diophantine approximation
-/

open MetaMathlibExt Filter MeasureTheory
open scoped ENNReal

example : wellApproximableSet (fun _ => 0) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨q, p, hp⟩ := hx.2.exists
  rw [zero_div] at hp
  exact (abs_nonneg _).not_gt hp

example : upperOrderAtInfinity (fun _ => 1) = 0 := by
  simp [upperOrderAtInfinity]

example (c r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n)
    (hI : ∀ n, Metric.closedBall (c n) (r n) ⊆ Set.Icc 0 1)
    (hr : Tendsto r atTop (nhds 0))
    (hfull : volume (Set.Icc 0 1 ∩
      limsup (fun n => Metric.closedBall (c n) (r n ^ (1 / 2 : ℝ))) atTop) = 1) :
    μH[(1 / 2 : ℝ)] (limsup (fun n => Metric.closedBall (c n) (r n)) atTop) = ∞ :=
  (hausdorffMeasure_limsup_closedBall_of_volume c r _ (by norm_num) (by norm_num)
    hr0 hI hr hfull).1

example : dimH (wellApproximableSet (fun q => ((q : ℝ) ^ (1 : ℝ))⁻¹)) = 1 := by
  rw [dimH_wellApproximableSet_rpow 1 le_rfl]
  norm_num

example (ψ : ℕ → ℝ) (h₀ : ∀ q, 0 < ψ q) (h₁ : ∀ q, ψ q ≤ 1 / 2) (hanti : Antitone ψ)
    (h : lowerOrderAtInfinity ψ = ∞) : dimH (wellApproximableSet ψ) = 0 := by
  simpa [h] using dimH_wellApproximableSet_dodson ψ h₀ h₁ hanti (h ▸ le_top)
