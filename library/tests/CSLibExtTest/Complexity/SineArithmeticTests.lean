/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.SineArithmetic
import all CSLibExt.Complexity.SineArithmetic

/-!
# Existential sine arithmetic and flat sine constraints: tests

Closed checks of the two decision problems on encoded instances: the system $x_0 = 1$,
$x_0 x_0 + 1 = 0$ is infeasible; a quadruple with tag $4$, which encodes no flat constraint, is a
no-instance; the sentence $\exists x_0\, (x_0 = 1)$ is a yes-instance; and the formula $x_0 = 1$,
which has a free variable, is a no-instance.
-/

namespace CSLibExtTest.Complexity.SineArithmetic

open CSLibExt.Complexity.SineArithmetic
open MetaMathlibExt.BitstringEncoding
open FirstOrder FirstOrder.Language

/-- The system $x_0 = 1$, $x_0 x_0 + 1 = 0$, encoded as `[(0, 0, 0, 0), (2, 0, 0, 0)]`, is a
no-instance of $F_{\sin}$. -/
theorem fSinDec_unit_inv : fSinDec (bitEncode [(0, 0, 0, 0), (2, 0, 0, 0)]) = false := by
  simp only [fSinDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨cs, hcs, v, hv⟩
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩ <;> simp at hcs
  obtain ⟨h₁, h₂⟩ := hcs
  cases c₁ <;> cases c₂ <;> simp [FlatConstraint.toRaw] at h₁ h₂
  obtain ⟨rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  have hu := hv (.unit 0) (by simp)
  have hi := hv (.inv 0 0) (by simp)
  simp only [FlatConstraint.Holds] at hu hi
  rw [hu] at hi
  norm_num at hi

/-- The list `[(4, 0, 0, 0)]`, whose tag $4$ encodes no flat constraint, is a no-instance of
$F_{\sin}$. -/
theorem fSinDec_bad_tag : fSinDec (bitEncode [(4, 0, 0, 0)]) = false := by
  simp only [fSinDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨cs, hcs, -⟩
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩ <;> simp at hcs
  cases c₁ <;> simp [FlatConstraint.toRaw] at hcs

/-- The sentence $\exists x_0\, (x_0 = 1)$, encoded as `[(3, 0), (2, 0), (0, 0), (1, 1)]`, is a
yes-instance of $E_{\sin}$. -/
theorem eSinDec_ex_eq_one : eSinDec (bitEncode [(3, 0), (2, 0), (0, 0), (1, 1)]) = true := by
  simp only [eSinDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨.ex 0 (.eq (Term.var 0) (Term.func (L := sinLanguage) SinFunc.one ![])), rfl, ?_,
    fun v => ⟨1, ?_⟩⟩
  · simp [SinFormula.freeVars, Term.varFinset]
  · simp only [SinFormula.Holds, Term.realize_var, Function.update_self]
    rfl

/-- The formula $x_0 = 1$, encoded as `[(2, 0), (0, 0), (1, 1)]`, has the free variable $x_0$, so
it is a no-instance of $E_{\sin}$. -/
theorem eSinDec_eq_one_free : eSinDec (bitEncode [(2, 0), (0, 0), (1, 1)]) = false := by
  simp only [eSinDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨φ, hφ, hfree, -⟩
  cases φ with
  | eq s t =>
    cases s with
    | var i =>
      simp [SinFormula.freeVars, Term.varFinset] at hfree
    | func f ts =>
      simp [SinFormula.tokens, termTokens, Term.listEncode] at hφ
  | lt s t => simp [SinFormula.tokens] at hφ
  | and φ ψ => simp [SinFormula.tokens] at hφ
  | or φ ψ => simp [SinFormula.tokens] at hφ
  | ex i φ => simp [SinFormula.tokens] at hφ

end CSLibExtTest.Complexity.SineArithmetic
