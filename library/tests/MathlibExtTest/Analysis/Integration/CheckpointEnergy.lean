/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.CheckpointEnergy

open Set MeasureTheory CheckpointEnergy

-- Jiří Lebl, Basic Analysis II, v6.3, §9.2, Exercise 9.2.8, p. 81, https://www.jirka.org/ra/.
-- The terminal parameter varies; the form needs continuity only on the image of the path.
example (n : ℕ) {γ : ℝ → Fin n → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    {ω : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ} (hω : ContinuousOn ω (γ '' Icc 0 1)) :
    ContDiffOn ℝ 1 (fun t => ∫ s in (0 : ℝ)..t, ω (γ s) (derivWithin γ (Icc 0 1) s))
      (Icc 0 1) := partial_line_integral hγ hω

-- With total displacement 2 and energy at most 8, the complete midpoint range is [0,2].
example (x : ℝ) : (∃ v : ℝ → ℝ, IntervalIntegrable v volume 0 1 ∧
    IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume 0 1 ∧ (∫ s in (0 : ℝ)..(1 / 2), v s) = x ∧
    (∫ s in (0 : ℝ)..1, v s) = 2 ∧ (∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2) ≤ 8) ↔ x ∈ Icc 0 2 := by
  rw [reachable_iff (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)]
  norm_num [smul_eq_mul, Real.norm_eq_abs, sq_abs, Set.mem_Icc]
  rw [abs_le]; constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

-- At the minimum energy the Hilbert midpoint must be the chord midpoint, not just nearby.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_hE : CompleteSpace E]
    {x y : E} {t : ℝ} (ht : t ∈ Ioo 0 1) {v : ℝ → E} (hv : IntervalIntegrable v volume 0 1)
    (hq : IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume 0 1) (hx : (∫ s in (0 : ℝ)..t, v s) = x)
    (hy : (∫ s in (0 : ℝ)..1, v s) = y) (he : (∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2) ≤ ‖y‖ ^ 2) :
    x = t • y := by
  have h := (reachable_iff ht x y _).mp ⟨v, hv, hq, hx, hy, he⟩
  have hz : ‖x - t • y‖ = 0 := by rw [sub_self, mul_zero] at h; nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

-- The analogous rigidity is false in the maximum norm: the broken path through (1,1)
-- costs just as little energy as the straight path from (0,0) to (2,0).
example : ∃ v : ℝ → ℝ × ℝ, IntervalIntegrable v volume 0 1 ∧
    IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume 0 1 ∧
    (∫ s in (0 : ℝ)..(1 / 2), v s) = (1, 1) ∧ (∫ s in (0 : ℝ)..1, v s) = (2, 0) ∧
    (∫ s in (0 : ℝ)..1, ‖v s‖ ^ 2) = 4 := by
  obtain ⟨v, hv, hq, hl, hr, he⟩ := (least_energy
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) ((1, 1) : ℝ × ℝ) (2, 0)).1
  refine ⟨v, hv, hq, hl, hr, ?_⟩
  rw [← he]; norm_num [Prod.norm_def, Real.norm_eq_abs]
