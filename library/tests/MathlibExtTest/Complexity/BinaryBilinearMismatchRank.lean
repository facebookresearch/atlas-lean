/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryBilinearMismatchRank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

open MathlibExt.Complexity Finset Module
open scoped BigOperators

example (B C : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ((Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)) :=
  (binary_bilinear_mismatch_rank B C).2.2.1

local notation "V" => Fin 2 → ZMod 2
local notation "W" => Fin 3 → ZMod 2

/-- The form $x_0 y_0$ on the same rectangular spaces. -/
noncomputable def mismatchForm₀ : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)

/-- The form $x_1 y_1$ on the same rectangular spaces. -/
noncomputable def mismatchForm₁ : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)

-- The form `x₀ y₀` is nonzero.
example : mismatchForm₀ ≠ 0 := by
  intro h
  have := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 0 1)
  simp [mismatchForm₀] at this

lemma finrank_range_mismatchForm₀ :
    finrank (ZMod 2) (LinearMap.range mismatchForm₀) = 1 := by
  have e : mismatchForm₀ =
      (LinearMap.toSpanSingleton (ZMod 2) _ (LinearMap.proj 0)) ∘ₗ (LinearMap.proj 0) := by
    ext x y; simp [mismatchForm₀]
  rw [e, LinearMap.range_comp_of_range_eq_top]
  · rw [← LinearMap.span_singleton_eq_range, finrank_span_singleton]
    intro h; have := LinearMap.congr_fun h (Pi.single 0 1); simp at this
  · exact LinearMap.range_eq_top.mpr (fun a => ⟨Pi.single 0 a, by simp⟩)

lemma finrank_range_mismatchForm₀₁ :
    finrank (ZMod 2) (LinearMap.range (mismatchForm₀ + mismatchForm₁)) = 2 := by
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 := LinearMap.congr_fun hx (Pi.single 0 1)
  have h1 := LinearMap.congr_fun hx (Pi.single 1 1)
  simp [mismatchForm₀, mismatchForm₁] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

-- Equal nonzero forms: the discrepancy has rank zero and the error is `0`.
example : (∑ x : V, ∑ y : W,
      if mismatchForm₀ x y ≠ mismatchForm₀ x y then (1 : ℝ) else 0) /
      ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) = 0 :=
  (binary_bilinear_mismatch_rank mismatchForm₀ mismatchForm₀).2.1 (by
    rw [show mismatchForm₀ - mismatchForm₀ = 0 by ext; simp, LinearMap.range_zero, finrank_bot])

-- Discrepancy `x₀ y₀`, of rank one: the error is `1/4`.
example : (∑ x : V, ∑ y : W,
      if mismatchForm₀ x y ≠ (0 : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) x y then (1 : ℝ) else 0) /
      ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) = 1 / 4 :=
  (binary_bilinear_mismatch_rank mismatchForm₀ 0).2.2.1 (by
    rw [show mismatchForm₀ - 0 = mismatchForm₀ by ext; simp]; exact finrank_range_mismatchForm₀)

-- Discrepancy `x₀ y₀ + x₁ y₁`, of rank two: the error is `3/8`.
example : (∑ x : V, ∑ y : W,
      if (mismatchForm₀ + mismatchForm₁) x y ≠ (0 : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) x y
      then (1 : ℝ) else 0) /
      ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) = 3 / 8 := by
  have h := (binary_bilinear_mismatch_rank (mismatchForm₀ + mismatchForm₁) 0).1
  rw [show mismatchForm₀ + mismatchForm₁ - 0 = mismatchForm₀ + mismatchForm₁ by ext; simp,
    finrank_range_mismatchForm₀₁] at h
  rw [h]; norm_num
