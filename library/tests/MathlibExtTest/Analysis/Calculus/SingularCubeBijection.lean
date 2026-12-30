/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SingularCubeBijection

open SingularCubeBijection Function

-- At (0,−2) a horizontal component is lost but a vertical component is multiplied by 12.
example : let D := fderiv ℝ (fun w : Fin 2 → ℝ => w ^ 3) ![0, -2]
    D ![3, -1] 0 = 0 ∧ D ![3, -1] 1 = -12 := by
  obtain ⟨-, -, hD⟩ := cube_properties 2
  constructor
  · simpa using hD ![0, -2] ![3, -1] 0
  · convert hD ![0, -2] ![3, -1] 1 using 1; norm_num

-- The unique inverse is differentiable at (1,−8), but not at (0,−8): a single zero suffices.
example : let G := invFun (fun w : Fin 2 → ℝ => w ^ 3)
    DifferentiableAt ℝ G (![1, -2] ^ (3 : ℕ)) ∧
      ¬DifferentiableAt ℝ G (![0, -2] ^ (3 : ℕ)) := by
  have hL := leftInverse_invFun (cube_properties 2).1.injective
  refine ⟨(inverse_differentiableAt_iff ![1, -2] (.of_forall hL)).mpr (fun i => ?_), fun hd => ?_⟩
  · fin_cases i <;> norm_num
  · exact ((inverse_differentiableAt_iff ![0, -2] (.of_forall hL)).mp hd 0) rfl

-- In dimension zero the coordinate condition is vacuous, so the non-differentiability claim
-- does not mistakenly include the unique point of that space.
example : DifferentiableAt ℝ (invFun (fun w : Fin 0 → ℝ => w ^ 3)) 0 := by
  have hL := leftInverse_invFun (cube_properties 0).1.injective
  have h := (inverse_differentiableAt_iff (0 : Fin 0 → ℝ) (.of_forall hL)).mpr (fun i => i.elim0)
  rw [zero_pow (by decide : 3 ≠ 0)] at h
  exact h

-- One and the same witness is onto a prescribed target and has zero derivative at the origin.
example : ∃ (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ), Injective F ∧ F x = ![-8, 27] ∧
    ContDiff ℝ 1 F ∧ fderiv ℝ F 0 = 0 := by
  obtain ⟨F, hb, hs, hz⟩ := exists_bijective_zero_fderiv 2
  obtain ⟨x, hx⟩ := hb.surjective ![-8, 27]
  exact ⟨F, x, hb.injective, hx, hs, hz.fderiv⟩
