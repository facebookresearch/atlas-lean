/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import MathlibExt.Logic.SpinelessEquations

/-!
# Tests for simple and spineless equations

Exercises `Spinal`, `Prespinal`, `Spineless`, `Expansive`, and `Holds` on concrete one- and
two-variable equations.
-/

namespace MathlibExtTest.Logic.SpinelessEquations

open SubstructuralLogic SimpleEquation

/-- The one-variable equation `x ≤ 1 ∨ x²`. -/
private def squareOrUnit : SimpleEquation 1 where
  positive := by decide
  rhs := {0, 2}
  nonempty := ⟨0, by simp⟩
  occurs i := ⟨2, by simp, by change (2 : ℕ) ≠ 0; decide⟩

/-- The one-variable equation `x ≤ x²`. -/
private def squareEq : SimpleEquation 1 where
  positive := by decide
  rhs := {2}
  nonempty := ⟨2, by simp⟩
  occurs i := ⟨2, by simp, by change (2 : ℕ) ≠ 0; decide⟩

-- `x ≤ 1 ∨ x²` is spinal (with its optional zero column), hence prespinal.
example : squareOrUnit.Prespinal := by
  apply prespinal_of_spinal
  refine ⟨by decide, fun _ ↦ Nat.zero_lt_one, ?_, fun _ _ ↦ 2,
    fun _ ↦ Nat.zero_lt_succ 1, ?_, ?_⟩
  · decide
  · intro i j hij
    exact (not_lt_of_ge (Subsingleton.elim j i).le hij).elim
  · decide

-- `x ≤ x²` is expansive under the identity substitution.
example : squareEq.Expansive := by
  refine ⟨1, ?_, ?_⟩
  · decide
  · intro d hd
    have h : d = (2 : Fin 1 → ℕ) := by simpa [squareEq] using hd
    subst h
    decide

-- `x ≤ 1 ∨ x²` is not expansive: its unit joinand `0` always maps to `0`.
example : ¬ squareOrUnit.Expansive := by
  rintro ⟨σ, hpos, hgt⟩
  have h0 : σ.mulVec 1 0 < σ.mulVec 0 0 := hgt 0 (by simp [squareOrUnit])
  simp at h0

-- In `ℚ` with its usual order, `x = 1/2` falsifies `x ≤ x²`.
example : ¬ squareEq.Holds ℚ := by
  intro h
  have hhalf := h (fun _ ↦ (1 / 2 : ℚ))
  simp only [squareEq, Finset.sup'_singleton, Fin.prod_univ_one] at hhalf
  norm_num at hhalf

-- With columns `(2, 0)` and `(1, 3)`, the first column has zero below its pivot while the
-- second column has a nonzero entry above its pivot.
private def twoColumnSpine (i j : Fin 2) : ℕ :=
  if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 1 else 3)

private def twoJoinands : Finset (Fin 2 → ℕ) := {twoColumnSpine 0, twoColumnSpine 1}

example : Spinal (1 : Fin 2 → ℕ) twoJoinands := by
  refine ⟨by decide, ?_, ?_, twoColumnSpine, ?_, ?_, ?_⟩ <;> decide

-- If the left column occurs on the right, the equation holds and is spineless.
example (E : SimpleEquation 2) (h : (1 : Fin 2 → ℕ) ∈ E.rhs) :
    E.Holds ℚ ∧ ¬ E.Prespinal :=
  ⟨E.holds_of_one_mem h, E.spineless_of_one_mem h⟩

end MathlibExtTest.Logic.SpinelessEquations
