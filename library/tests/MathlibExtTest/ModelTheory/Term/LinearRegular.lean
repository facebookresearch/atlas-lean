/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.ModelTheory.Term.LinearRegular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for linear-regular terms and equations

In a language with one constant `c` and one binary function symbol `f`: `f(x₀, x₁)` is
linear-regular in the context of two variables, `f(x₀, x₀)` is not, the constant is linear-regular
only in the empty context, and `f(x₀, x₁) = f(x₁, x₀)` is a linear-regular equation.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Term

/-- The function symbols of the test language: one constant and one binary symbol. -/
def testFunctions : ℕ → Type
  | 0 => Unit
  | 2 => Unit
  | _ => Empty

/-- The test language, with no relation symbols. -/
def testLanguage : Language := ⟨testFunctions, fun _ => Empty⟩

/-- The binary function symbol `f`. -/
def fSym : testLanguage.Functions 2 := (() : Unit)

/-- The constant `c`. -/
def cSym : testLanguage.Functions 0 := (() : Unit)

/-- The term `f(s, t)`. -/
def fApp {n : ℕ} (s t : testLanguage.Term (Fin n)) : testLanguage.Term (Fin n) :=
  func fSym ![s, t]

/-- The constant term `c`. -/
def cTerm {n : ℕ} : testLanguage.Term (Fin n) := func cSym ![]

-- `f(x₀, x₁)` is linear-regular in the context `⟨x₀, x₁⟩`.
example : (fApp (var 0) (var 1) : testLanguage.Term (Fin 2)).IsLinearRegular := by
  intro i
  fin_cases i <;> simp [fApp, occurrences, Fin.sum_univ_two]

-- `f(x₀, x₀)` is not linear-regular in the context `⟨x₀⟩`: `x₀` occurs twice.
example : ¬(fApp (var 0) (var 0) : testLanguage.Term (Fin 1)).IsLinearRegular := by
  intro h
  have h0 := h 0
  simp [fApp, occurrences, Fin.sum_univ_two] at h0

-- `f(x₀, x₀)` is not linear-regular in the context `⟨x₀, x₁⟩` either: `x₁` does not occur.
example : ¬(fApp (var 0) (var 0) : testLanguage.Term (Fin 2)).IsLinearRegular := by
  intro h
  have h1 := h 1
  simp [fApp, occurrences, Fin.sum_univ_two] at h1

-- The constant `c` is linear-regular in the empty context, and not in the context `⟨x₀⟩`.
example : (cTerm : testLanguage.Term (Fin 0)).IsLinearRegular := fun i => i.elim0

example : ¬(cTerm : testLanguage.Term (Fin 1)).IsLinearRegular := by
  intro h
  have h0 := h 0
  simp [cTerm, occurrences] at h0

-- `f(x₀, x₁) = f(x₁, x₀)` is a linear-regular equation in the context `⟨x₀, x₁⟩`.
example : IsLinearRegularEquation
    ((fApp (var 0) (var 1), fApp (var 1) (var 0)) :
      testLanguage.Term (Fin 2) × testLanguage.Term (Fin 2)) := by
  constructor <;> intro i <;> fin_cases i <;> simp [fApp, occurrences, Fin.sum_univ_two]

-- `f(x₀, x₁) = x₀` is not: its right side misses `x₁`.
example : ¬IsLinearRegularEquation
    ((fApp (var 0) (var 1), var 0) : testLanguage.Term (Fin 2) × testLanguage.Term (Fin 2)) := by
  rintro ⟨-, h⟩
  have h1 := h 1
  simp [occurrences] at h1
