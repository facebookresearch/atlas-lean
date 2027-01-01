/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.ModelTheory.OrderedExponentialField.Basic

namespace OrderedExponentialField.Tests

/-- The logarithm of the real exponential is the natural logarithm. -/
example (x : {x : ℝ // 0 < x}) : realExponential.log x = Real.log x := by
  apply Real.exp_injective
  rw [Real.exp_log x.2, ← exp_realExponential, Exponential.exp_log]

/-- The whole field is exponentially closed. -/
example : realExponential.IsExponentiallyClosed ⊤ := by
  rw [Exponential.isExponentiallyClosed_iff]
  ext y
  refine ⟨fun ⟨x, _, h⟩ ↦ ⟨trivial, h ▸ Real.exp_pos x⟩, fun h ↦ ?_⟩
  exact ⟨Real.log y, trivial, Real.exp_log h.2⟩

/-- Over the rational numbers, the identity has derivative one. -/
example (a : ℚ) : HasDerivativeAt (fun x : ℚ ↦ x) 1 a := by
  intro ε hε
  refine ⟨1, one_pos, fun h h0 _ ↦ ?_⟩
  have : h ≠ 0 := abs_pos.1 h0
  simpa [this] using hε

/-- Over the rational numbers, the absolute value has no derivative at zero. -/
example : ¬IsDifferentiableAt (fun x : ℚ ↦ |x|) 0 := by
  rintro ⟨b, hb⟩
  obtain ⟨δ, hδ, h⟩ := hb 1 one_pos
  have hd : 0 < δ / 2 := by positivity
  have hd' : δ / 2 < δ := half_lt_self hδ
  have h1 := h (δ / 2) (by rwa [abs_of_pos hd]) (by rwa [abs_of_pos hd])
  have h2 := h (-(δ / 2)) (by rwa [abs_neg, abs_of_pos hd]) (by rwa [abs_neg, abs_of_pos hd])
  simp only [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos hd, div_neg,
    div_self hd.ne'] at h1 h2
  rw [abs_lt] at h1 h2
  linarith

/-- The function `x * e x` is an `e`-polynomial in one variable. -/
example (e : ℚ → ℚ) (A : Subring ℚ) :
    (fun x : Fin 1 → ℚ ↦ x 0 * e (x 0)) ∈ ePolynomials e A 1 :=
  mem_ePolynomials_iff.2 ⟨.X (.inl 0) * .X (.inr 0), by simp⟩

/-- A constant outside `A` is not an `e`-polynomial over `A` in no variables. -/
example (e : ℚ → ℚ) : (fun _ : Fin 0 → ℚ ↦ (1 / 2 : ℚ)) ∉
    ePolynomials e (Int.castRingHom ℚ).range 0 := by
  rw [mem_ePolynomials_zero_iff]
  rintro ⟨_, ⟨m, rfl⟩, h⟩
  have h2 : (1 : ℚ) = 2 * m := by linarith [h default, eq_intCast (Int.castRingHom ℚ) m]
  have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
  lia

end OrderedExponentialField.Tests
