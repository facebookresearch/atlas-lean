/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009

/-! Tests for the Pólya–Schoenberg conjecture: two convex functions in `S`, a function in `S` that is
not convex, and Hadamard products. -/

open Complex Metric Set
open MathlibExt.Analysis.UnivalentClassSShared

namespace MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted

/-- The identity is a convex function in `S`. -/
private theorem isConvexUnivalent_id : IsConvexUnivalent fun z ↦ z :=
  ⟨⟨differentiableOn_id, injOn_id _, rfl, deriv_id 0⟩, by simpa using convex_ball (0 : ℂ) 1⟩

private theorem one_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  rw [mem_ball_zero_iff, ← sub_eq_zero.1 h, norm_one] at hz
  exact lt_irrefl _ hz

/-- `z / (1 - z)` maps the unit disc onto the half-plane `re w > -1/2`. -/
private theorem image_div_one_sub :
    (fun z : ℂ ↦ z / (1 - z)) '' ball 0 1 = {w | -1 / 2 < w.re} := by
  have key : ∀ w : ℂ, ‖w‖ < ‖1 + w‖ ↔ -1 / 2 < w.re := by
    intro w
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im]
    constructor <;> intro h <;> linarith
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := one_sub_ne_zero hz
    refine (key _).1 ?_
    have h2 : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp; ring
    simp only [h2, norm_div, norm_one]
    exact div_lt_div_of_pos_right (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 h1)
  · intro hw
    have h1 := (key w).2 hw
    have h2 : 1 + w ≠ 0 := norm_pos_iff.1 ((norm_nonneg w).trans_lt h1)
    refine ⟨w / (1 + w), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div]
      exact (div_lt_one (norm_pos_iff.2 h2)).2 h1
    · have h3 : 1 - w / (1 + w) = 1 / (1 + w) := by field_simp; ring
      simp only [h3]
      field_simp

/-- `z / (1 - z)` is a convex function in `S`, with an unbounded image. -/
private theorem isConvexUnivalent_div_one_sub : IsConvexUnivalent fun z ↦ z / (1 - z) := by
  refine ⟨⟨?_, ?_, by simp, ?_⟩, ?_⟩
  · exact fun z hz ↦ (differentiableAt_id.div (by fun_prop)
      (one_sub_ne_zero hz)).differentiableWithinAt
  · intro z hz w hw h
    have h1 := one_sub_ne_zero hz
    have h2 := one_sub_ne_zero hw
    simp only [] at h
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
  · have h := ((hasDerivAt_id' (0 : ℂ)).fun_div ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
      (by simp)).deriv
    simpa using h
  · rw [image_div_one_sub]
    exact convex_halfSpace_re_gt _

/-- The theorem applies to both, and to their Hadamard product. -/
example : IsConvexUnivalent (hadamardProduct (hadamardProduct (fun z ↦ z / (1 - z)) fun z ↦ z)
    fun z ↦ z / (1 - z)) :=
  hadamardProductOfConvexIsConvex_holds _ _ (hadamardProductOfConvexIsConvex_holds _ _
    isConvexUnivalent_div_one_sub isConvexUnivalent_id) isConvexUnivalent_div_one_sub

/-- The Hadamard product of a function in `S` with the identity is the identity. -/
example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) (z : ℂ) :
    hadamardProduct f (fun z ↦ z) z = z := by
  rw [hadamardProduct, tsum_eq_single 1]
  · simp [taylorCoeff, iteratedDeriv_fun_id, hf.2.2.2]
  · intro n hn
    rcases n with _ | n
    · simp [taylorCoeff]
    · have : n ≠ 0 := by simpa using hn
      simp [taylorCoeff, iteratedDeriv_fun_id, this]

/-- `z + z ^ 2 / 2` is in `S`, but it is not convex: its image contains the images of
`-3 / 4 ± I / 2` but not their midpoint. -/
example : IsNormalizedUnivalent (fun z ↦ z + z ^ 2 / 2) ∧
    ¬ IsConvexUnivalent fun z ↦ z + z ^ 2 / 2 := by
  refine ⟨⟨by fun_prop, ?_, by simp, ?_⟩, fun h ↦ ?_⟩
  · intro z hz w hw h
    have h1 : (z - w) * (2 + (z + w)) = 0 := by linear_combination 2 * h
    refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h2 ↦ ?_)
    have h3 : ‖z + w‖ < 2 := (norm_add_le z w).trans_lt (by
      linarith [mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 hw])
    rw [show z + w = -2 by linear_combination h2] at h3
    simp at h3
  · have h := ((hasDerivAt_id' (0 : ℂ)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_pow 2).div_const
      2)).deriv
    simpa using h
  · have hmem : ∀ z : ℂ, normSq z < 1 → z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm]
      exact hz
    have h1 : (⟨-3 / 4, 1 / 2⟩ : ℂ) ∈ ball (0 : ℂ) 1 := hmem _ (by norm_num [normSq_apply])
    have h2 : (⟨-3 / 4, -1 / 2⟩ : ℂ) ∈ ball (0 : ℂ) 1 := hmem _ (by norm_num [normSq_apply])
    obtain ⟨z, hz, hz'⟩ := h.2 (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h3 : (1 + z) ^ 2 = -3 / 16 := by
      have h4 : (z + z ^ 2 / 2) = -19 / 32 := by
        simp only [] at hz'
        rw [hz']
        apply Complex.ext <;> norm_num [pow_two]
      linear_combination 2 * h4
    have hre := congrArg Complex.re h3
    have him := congrArg Complex.im h3
    have h5 : normSq z < 1 := by
      rw [← Complex.sq_norm, sq_lt_one_iff₀ (norm_nonneg z)]
      exact mem_ball_zero_iff.1 hz
    rw [normSq_apply] at h5
    norm_num [pow_two] at hre him
    have him' : z.im * (1 + z.re) = 0 := by linarith
    rcases mul_eq_zero.1 him' with h | h
    · rw [h] at hre
      nlinarith
    · rw [h] at hre
      nlinarith

end MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted
