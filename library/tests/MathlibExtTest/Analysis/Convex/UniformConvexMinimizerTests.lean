/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.UniformConvexMinimizer

/-! Tests for minimum attainment of uniformly convex functions. -/

private theorem uniformConvexOn_sq {s : Set ℝ} (hs : Convex ℝ s) :
    UniformConvexOn s (fun r ↦ r ^ 2) (fun x ↦ x ^ 2) := by
  refine ⟨hs, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  obtain rfl := eq_sub_of_add_eq hab
  ring_nf
  rfl

-- The attained minimum is at the boundary, even though the feasible set is unbounded.
private theorem sq_attains_minimum_at_boundary : ∃ x ∈ Set.Ici (1 : ℝ), IsMinOn (fun y ↦ y ^ 2) (Set.Ici 1) x ∧ x = 1 := by
  obtain ⟨x, hx, hmin⟩ := (uniformConvexOn_sq (convex_Ici (1 : ℝ))).exists_isMinOn
    (fun _ hr ↦ sq_pos_of_pos hr) isClosed_Ici ⟨1, le_rfl⟩
    (continuous_id.pow 2).continuousOn
  have hx' : 1 ≤ x := hx
  have hle : x ^ 2 ≤ (1 : ℝ) ^ 2 := hmin (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl)
  exact ⟨x, hx, hmin, le_antisymm (by nlinarith) hx'⟩

-- Linear perturbation moves the minimizer to 2 without changing the modulus.
private theorem sq_sub_linear_attains_minimum : ∃ x ∈ Set.Ici (1 : ℝ),
    IsMinOn (fun y ↦ y ^ 2 - 4 * y) (Set.Ici 1) x ∧ x = 2 := by
  let p : ℝ →L[ℝ] ℝ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hf := uniformConvexOn_sq (convex_Ici (1 : ℝ))
  have hpert : UniformConvexOn (Set.Ici (1 : ℝ)) (fun r ↦ r ^ 2)
      (fun y ↦ y ^ 2 - p y) := by
    simpa [Pi.sub_def] using hf.sub (p.toLinearMap.concaveOn hf.1).uniformConcaveOn_zero
  have hp (y : ℝ) : p y = 4 * y := rfl
  obtain ⟨x, hx, hmin⟩ := hpert.exists_isMinOn
    (fun _ hr ↦ sq_pos_of_pos hr) isClosed_Ici ⟨1, le_rfl⟩
    ((continuous_id.pow 2).sub p.continuous).continuousOn
  have hle : x ^ 2 - p x ≤ (2 : ℝ) ^ 2 - p 2 := hmin (by norm_num)
  rw [hp, hp] at hle
  refine ⟨x, hx, ?_, by nlinarith [sq_nonneg (x - 2)]⟩
  intro y hy
  change x ^ 2 - 4 * x ≤ y ^ 2 - 4 * y
  simpa only [hp] using (show x ^ 2 - p x ≤ y ^ 2 - p y from hmin hy)

-- The modulus dips at 1, but remains positive at every positive distance.
private theorem sq_attains_minimum_with_nonmonotone_modulus :
    let φ : ℝ → ℝ := fun r ↦ if r = 1 then 1 / 2 else r ^ 2
    ¬ MonotoneOn φ (Set.Ioi 0) ∧
      ∃ x ∈ Set.Ici (1 : ℝ), IsMinOn (fun y ↦ y ^ 2) (Set.Ici 1) x := by
  dsimp only
  have hφ : UniformConvexOn (Set.Ici (1 : ℝ)) (fun r ↦ if r = 1 then 1 / 2 else r ^ 2)
      (fun x ↦ x ^ 2) :=
    (uniformConvexOn_sq (convex_Ici 1)).mono (fun r ↦ by split_ifs with h <;> subst_vars <;> norm_num)
  have hpos : ∀ r > 0, 0 < (if r = 1 then (1 / 2 : ℝ) else r ^ 2) := by
    intro r hr
    split_ifs
    · norm_num
    · exact sq_pos_of_pos hr
  refine ⟨?_, hφ.exists_isMinOn hpos isClosed_Ici ⟨1, le_rfl⟩ (continuous_id.pow 2).continuousOn⟩
  intro hmono
  have h := hmono (show (3 / 4 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  norm_num at h

-- Removing closedness leaves all the other hypotheses and destroys attainment.
private theorem sq_does_not_attain_minimum_on_open_ray :
    UniformConvexOn (Set.Ioi (0 : ℝ)) (fun r ↦ r ^ 2) (fun x ↦ x ^ 2) ∧
    (∀ r : ℝ, 0 < r → 0 < r ^ 2) ∧
    (Set.Ioi (0 : ℝ)).Nonempty ∧ ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi 0) ∧
    ¬ ∃ x ∈ Set.Ioi (0 : ℝ), IsMinOn (fun y ↦ y ^ 2) (Set.Ioi 0) x := by
  refine ⟨uniformConvexOn_sq (convex_Ioi _), (fun _ hr ↦ sq_pos_of_pos hr),
    ⟨1, zero_lt_one⟩, (continuous_id.pow 2).continuousOn, ?_⟩
  rintro ⟨x, hx, hmin⟩
  have hxpos : 0 < x := hx
  have hhalf : x / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hxpos
  have hle : x ^ 2 ≤ (x / 2) ^ 2 := hmin hhalf
  nlinarith [sq_pos_of_pos hxpos]
