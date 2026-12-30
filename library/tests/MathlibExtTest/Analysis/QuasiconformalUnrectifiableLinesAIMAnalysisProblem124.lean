/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124

/-!
# Consequences for vertical unit segments and straight chords

The images of uncountably many vertical unit segments have infinite variation. For two
distinct selected lines, the chord joining the images of their real intercepts must
leave the image of the union.
-/

namespace MathlibExtTest.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124

open MathlibExt.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124Wanted

example : ∃ f : ℂ ≃ₜ ℂ, IsQuasiconformal f ∧
    ¬ {x : ℝ | ¬ BoundedVariationOn (fun t : ℝ => f (x + t * Complex.I))
      (Set.Icc 0 1)}.Countable := by
  obtain ⟨f, hf, E, hE, h⟩ := qcMapUnrectifiableImagesOfUncountablyManyLines_holds
  refine ⟨f, hf, fun hc => hE (hc.mono ?_)⟩
  intro x hx hv
  refine h ⟨fun t => f (x + t * Complex.I), ?_, hv, ?_, 1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
  · exact (f.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  · intro t _
    exact ⟨x + t * Complex.I, by simpa using hx, rfl⟩
  · intro he
    simpa using f.injective he

example : ∃ f : ℂ ≃ₜ ℂ, IsQuasiconformal f ∧ ∃ E : Set ℝ, ¬ E.Countable ∧
    ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      f x + t * (f y - f x) ∉ f '' {z : ℂ | z.re ∈ E} := by
  obtain ⟨f, hf, E, hE, h⟩ := qcMapUnrectifiableImagesOfUncountablyManyLines_holds
  refine ⟨f, hf, E, hE, ?_⟩
  intro x hx y hy hxy
  let γ (t : ℝ) := f x + t * (f y - f x)
  have h₀ : γ 0 = f x := by simp [γ]
  have h₁ : γ 1 = f y := by simp [γ, add_comm (f x)]
  have hl : LipschitzWith ‖f y - f x‖₊ γ := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun s t => ?_
    simp [γ, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, mul_comm]
  have hv : BoundedVariationOn γ (Set.Icc 0 1) := by
    have hloc := (hl.lipschitzOnWith (s := Set.Icc 0 1)).locallyBoundedVariationOn 0 1
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rwa [Set.inter_self] at hloc
  by_contra hn
  refine h ⟨γ, hl.continuous.continuousOn, hv, ?_, 1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he | hpos
    · rw [← he, h₀]
      exact ⟨x, hx, rfl⟩
    rcases ht.2.eq_or_lt with he | hlt
    · rw [he, h₁]
      exact ⟨y, hy, rfl⟩
    by_contra hmiss
    exact hn ⟨t, ⟨hpos, hlt⟩, hmiss⟩
  · rw [h₀, h₁]
    exact f.injective.ne (Complex.ofReal_injective.ne hxy.symm)

end MathlibExtTest.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124
