/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.AutFreeGroupDehnFunctionAMR109Problem0300

/-!
# Tests for the exponential Dehn functions of `Aut(F_n)` and `Out(F_n)`

The theorem is used for `Aut(F_4)` and for `Out(F_5)`. Both groups are finitely presented. The
group `Out(F_5)` has a finite presentation with an at least exponential Dehn function, and all its
finite presentations have at most exponential Dehn functions. The last example deduces that no
finite presentation of `Aut(F_4)` has a bounded Dehn function.
-/

namespace MathlibExtTest.GroupTheory.AutFreeGroupDehnFunctionAMR109Problem0300

open MathlibExt.GroupTheory.AutFreeGroupDehnFunctionAMR109Problem0300Wanted
open MathlibExt.GroupTheory.OutFreeGroupShared

/-- `Aut(F_4)` has a finite presentation. -/
example : ∃ (α : Type) (_ : Fintype α) (R : Set (FreeGroup α)),
    R.Finite ∧ Nonempty (PresentedGroup R ≃* MulAut (FreeGroup (Fin 4))) :=
  (autOutDehnFunctionsExponential_holds 4 (by decide)).1.1

/-- `Out(F_5)` has a finite presentation whose Dehn function is at least exponential. -/
example : ∃ (α : Type) (_ : Fintype α) (R : Set (FreeGroup α)),
    R.Finite ∧ Nonempty (PresentedGroup R ≃* OutFreeGroup 5) ∧
      DehnLE (fun m => 2 ^ m) (dehnFunction R) := by
  obtain ⟨⟨α, hα, R, hR, e⟩, h⟩ := (autOutDehnFunctionsExponential_holds 5 (by decide)).2
  exact ⟨α, hα, R, hR, e, (h α R hR e).2⟩

/-- Every finite presentation of `Out(F_5)` has an at most exponential Dehn function. -/
example (α : Type) [Fintype α] (R : Set (FreeGroup α)) (hR : R.Finite)
    (e : PresentedGroup R ≃* OutFreeGroup 5) :
    ∃ C : ℕ, ∀ m, dehnFunction R m ≤ C * 2 ^ (C * m + C) + C * m + C := by
  obtain ⟨C, -, hC⟩ := ((autOutDehnFunctionsExponential_holds 5 (by decide)).2.2 α R hR ⟨e⟩).1
  exact ⟨C, hC⟩

/-- No finite presentation of `Aut(F_4)` has a bounded Dehn function. -/
example (α : Type) [Fintype α] (R : Set (FreeGroup α)) (hR : R.Finite)
    (e : PresentedGroup R ≃* MulAut (FreeGroup (Fin 4))) (B : ℕ) :
    ∃ m, B < dehnFunction R m := by
  by_contra! h
  obtain ⟨C, -, hC⟩ := ((autOutDehnFunctionsExponential_holds 4 (by decide)).1.2 α R hR ⟨e⟩).2
  -- `2 ^ m` would be at most `C * B + C * m + C`, which fails for `m = 2 * k`, `k` large
  have h1 : ∀ m, 2 ^ m ≤ C * B + C * m + C := fun m =>
    (hC m).trans (by have := Nat.mul_le_mul_left C (h (C * m + C)); omega)
  set k := C * B + 3 * C + 1 with hk
  have h2 := h1 (2 * k)
  have h3 : k < 2 ^ k := Nat.lt_two_pow_self
  have h4 : (k + 1) * (k + 1) ≤ 2 ^ (2 * k) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul h3 h3
  have h5 : C * (2 * k) ≤ k * k := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h6 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  omega

end MathlibExtTest.GroupTheory.AutFreeGroupDehnFunctionAMR109Problem0300
