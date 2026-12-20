/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Basis.PrescribedTightDual

open Module LinearMap MathlibExt.Analysis.InnerProductSpace.FiniteFrame
open scoped InnerProductSpace ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Basis.PrescribedTightDual

-- With no excess, positivity alone is insufficient: even a positive correction is forbidden
-- unless it vanishes. Thus the canonical dual's operator is the only possible tight target.
private theorem zero_excess {K E ι : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] [CompleteSpace E] [Fintype ι] {f : ι → E}
    {A B c : ℝ}
    (hf : IsFrame (𝕜 := K) f A B) (hc : 0 < c) (he : Fintype.card ι = finrank K E) :
    (∃ g : ι → E, IsFrame (𝕜 := K) g c c ∧ ∀ x, ∑ i, inner K (g i) x • f i = x) ↔
      (c : K) • LinearMap.id = (frameOperatorInv hf).toLinearMap := by
  rw [exists_tight_dual_iff hf hc]; simp only [he, Nat.sub_self, Nat.le_zero,
    Submodule.finrank_eq_zero, LinearMap.range_eq_bot, sub_eq_zero]
  exact ⟨And.right, fun h ↦ ⟨by rw [h, sub_self]; exact LinearMap.isPositive_zero, h⟩⟩

-- A single unit vector on the real line cannot have a 2-tight dual, although the correction
-- from the canonical bound is the positive identity.
example : ¬ ∃ g : Unit → ℝ, IsFrame (𝕜 := ℝ) g 2 2 ∧
    ∀ x, ∑ i, inner ℝ (g i) x • (1 : ℝ) = x := by
  let f : Unit → ℝ := fun _ ↦ 1
  have hf : IsFrame (𝕜 := ℝ) f 1 1 := by
    refine ⟨zero_lt_one, zero_lt_one, fun x ↦ ?_⟩; simp [f, RCLike.inner_apply]
  have hS : frameOperator (𝕜 := ℝ) f = 1 := by
    simpa using frameOperator_eq_smul_one_of_isTightFrame hf
  have hi := frameOperator_comp_frameOperatorInv hf
  rw [hS] at hi
  intro hg
  have h := (zero_excess hf (show (0 : ℝ) < 2 by norm_num) (by simp)).mp hg
  have h₁ := LinearMap.congr_fun h 1
  have h₂ := DFunLike.congr_fun hi 1
  change 2 * 1 = frameOperatorInv hf 1 at h₁
  change frameOperatorInv hf 1 = 1 at h₂
  linarith

-- Two equal unit vectors on the complex line have excess one. All positive bounds from 1/2
-- upward occur, not just the canonical dual's bound. In particular smaller bounds are impossible.
example {c : ℝ} (hc : 0 < c) :
    (∃ g : Fin 2 → ℂ, IsFrame (𝕜 := ℂ) g c c ∧ ∀ x, ∑ i, inner ℂ (g i) x • (1 : ℂ) = x) ↔
      1 / 2 ≤ c := by
  let f : Fin 2 → ℂ := fun _ ↦ 1
  have hf : IsFrame (𝕜 := ℂ) f 2 2 := by
    refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    simp [f, RCLike.inner_apply]
  change (∃ g, IsFrame (𝕜 := ℂ) g c c ∧ ∀ x, ∑ i, inner ℂ (g i) x • f i = x) ↔ _
  rw [exists_tight_dual_iff hf hc]
  have hS : frameOperator (𝕜 := ℂ) f = (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    simpa using frameOperator_eq_smul_one_of_isTightFrame hf
  have hi : (frameOperatorInv hf).toLinearMap = (1 / 2 : ℂ) • LinearMap.id := by
    apply LinearMap.ext; intro x
    have h := DFunLike.congr_fun (frameOperator_comp_frameOperatorInv hf) x
    rw [hS] at h
    change 2 * (frameOperatorInv hf x) = x at h
    change frameOperatorInv hf x = (1 / 2 : ℂ) * x
    linear_combination (1 / 2 : ℂ) * h
  let D : ℂ →ₗ[ℂ] ℂ := ((c : ℂ) - 1 / 2) • LinearMap.id
  change (((c : ℂ) • LinearMap.id - (frameOperatorInv hf).toLinearMap).IsPositive ∧ _) ↔ _
  have hr (T : ℂ →ₗ[ℂ] ℂ) : finrank ℂ T.range ≤ Fintype.card (Fin 2) - finrank ℂ ℂ := by
    simpa using Submodule.finrank_le T.range
  rw [and_iff_left (hr _), hi, ← sub_smul]
  change D.IsPositive ↔ _
  have hn : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≠ 0 := by
    intro h; have H := LinearMap.congr_fun h 1; simp at H
  rw [show D.IsPositive ↔ 0 ≤ (c : ℂ) - 1 / 2 from
    LinearMap.isPositive_id.isPositive_smul_iff hn, sub_nonneg, RCLike.le_iff_re_im]
  norm_num

end MathlibExtTest.LinearAlgebra.Basis.PrescribedTightDual
