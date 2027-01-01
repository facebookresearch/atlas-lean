/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.ModelTheory.OrderedExponentialField.Language

namespace OrderedExponentialField.Tests

open FirstOrder FirstOrder.Language FirstOrder.OrderedExpRing

/-- The language of ordered exponential rings has exactly one unary function symbol other than
negation, and one binary relation symbol. -/
example (f : orderedExpRing.Functions 1) :
    f = Sum.inl (Sum.inl ringFunc.neg) ∨ f = Sum.inr exponentialFunc.exp := by
  rcases f with (f | f) | f
  · cases f; exact .inl rfl
  · exact f.elim
  · cases f; exact .inr rfl

example (r : orderedExpRing.Relations 2) : r = Sum.inl (Sum.inr strictOrderRel.lt) := by
  rcases r with (r | r) | r
  · exact r.elim
  · cases r; rfl
  · exact r.elim

/-- The exponential `x ↦ e ^ (2 * x)` on the real numbers. -/
noncomputable def doubleExponential : Exponential ℝ :=
  .ofFun (fun x ↦ Real.exp (2 * x)) (fun x y ↦ by rw [mul_add, Real.exp_add])
    (fun _ _ h ↦ Real.exp_strictMono (by linarith)) (fun _ ↦ Real.exp_pos _)
    fun y hy ↦ ⟨Real.log y / 2, by rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hy]⟩

/-- An ordered exponential field need not satisfy `EXP`. -/
example : ¬doubleExponential.IsEXP := by
  rw [Exponential.isEXP_iff]
  intro h
  have h1 := (hasDerivativeAt_iff_hasDerivAt _ _ _).1 (h 0)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * 0) * (2 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
  have h3 := h1.unique h2
  norm_num [doubleExponential] at h3

/-- It is nevertheless a model of the theory of ordered exponential fields. -/
example : letI := doubleExponential.toStructure; ℝ ⊨ theory := doubleExponential.model_theory

/-- The equation `exp x = 2` is solvable, as a sentence of the existential polynomial theory. -/
example : existsPolySentence (n := 1) (.X (.inr 0) - 2) ∈ realExpExistsPolyTheory := by
  refine ⟨(realize_existsPolySentence realExponential _).2 ⟨fun _ ↦ Real.log 2, ?_⟩, 1, _, rfl⟩
  simp [Real.exp_log]

/-- The equation `exp x = 0` is not solvable. -/
example : existsPolySentence (n := 1) (.X (.inr 0)) ∉ realExpExistsPolyTheory := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := (realize_existsPolySentence realExponential _).1 h
  simp at hx

/-- The inequality `exp x - x > 0` holds, as a sentence of the universal polynomial theory. -/
example : forallPolySentence (n := 1) (.X (.inr 0) - .X (.inl 0)) ∈ realExpForallPolyTheory := by
  refine ⟨(realize_forallPolySentence realExponential _).2 fun x ↦ ?_, 1, _, rfl⟩
  have := Real.add_one_le_exp (x 0)
  simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, exp_realExponential]
  linarith

end OrderedExponentialField.Tests
