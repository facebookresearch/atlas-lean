/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.ExistentialThirdOrderArithmetic

namespace Cslib.Decidability
open ThirdOrderArithmetic TypedFirstOrder

private def args₂ {m : ℕ} {Δ : List ArithmeticSort} {s t : ArithmeticSort}
    (a : Term signature (Parameters m) Δ s) (b : Term signature (Parameters m) Δ t) :
    (i : Fin 2) → Term signature (Parameters m) Δ ([s, t].get i) :=
  Fin.cases a (Fin.cases b (fun i ↦ i.elim0))

-- One functional suffices, and the defined set excludes zero.
private def positive : Matrix 1 :=
  ⟨.all .function (.atom .lt (args₂
    (.app .applyFunctional (args₂ (.free 0) (.bound .zero)))
    (.free ()))), by simp [IsArithmetical]⟩

example : IsSigmaTwoOne {x : ℕ | 0 < x} := by
  refine ⟨0, positive, fun x ↦ ?_⟩
  change 0 < x ↔ ∃ F : Fin 1 → (ℕ → ℕ) → ℕ, ∀ g : ℕ → ℕ, F 0 g < x
  exact ⟨fun hx ↦ ⟨fun _ _ ↦ 0, fun _ ↦ hx⟩,
    fun ⟨F, hF⟩ ↦ Nat.lt_of_le_of_lt (Nat.zero_le (F 0 (fun _ ↦ 0))) (hF fun _ ↦ 0)⟩

-- The matrix can say that there is a function taking the value x at every natural number.
private def someConstant : Matrix 1 :=
  ⟨.implies (.all .function (.implies (.all .number (.equal
    (.app .applyFunction (args₂ (.bound (.succ .zero)) (.bound .zero)))
    (.free (s := ArithmeticSort.number) ()))) .falsum)) .falsum, by simp [IsArithmetical]⟩

example (x : ℕ) (F : Fin 1 → (ℕ → ℕ) → ℕ) : someConstant.Realize x F := by
  intro h
  exact h (fun _ ↦ x) (fun _ ↦ rfl)

-- A functional quantifier is forbidden even when nested under allowed syntax.
example : ¬ IsArithmetical
    (.all .number (.implies (.all .functional .falsum) .falsum) :
      TypedFirstOrder.Formula signature (Parameters 1) []) := by
  intro h
  exact h.1

end Cslib.Decidability
