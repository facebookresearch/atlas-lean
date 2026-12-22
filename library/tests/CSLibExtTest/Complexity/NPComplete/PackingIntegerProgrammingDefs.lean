/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PackingIntegerProgrammingDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PackingIntegerProgrammingInstance) :
    packingIntegerProgrammingDec (bitEncode i) = true ↔
      WellFormed i ∧ PackingIntegerProgrammingFeasible i := by
  simp [packingIntegerProgrammingDec, bitDecode_bitEncode]

/-- A sum over an index type with one element is its one term. -/
private theorem sum_one {n : ℕ} (hn : n = 1) (f : Fin n → ℚ) : ∑ j, f j = f ⟨0, by omega⟩ := by
  subst hn; simp

/-- One row `(1)`, `b = (1)`, `c = (c₀)`, and the bound `K`. -/
private abbrev oneVar (c₀ : ℕ × ℕ) (K : ℕ) : PackingIntegerProgrammingInstance :=
  ([[(1, 1)]], [(1, 1)], [c₀], K)

/-- `x = 1` fits `1 ≤ 1` and reaches `1 ≥ 1`. -/
private theorem one_feasible : PackingIntegerProgrammingFeasible (oneVar (1, 1) 1) := by
  refine ⟨fun _ => 1, fun _ => le_rfl, fun r => ?_, ?_⟩
  · rw [sum_one (n := (oneVar (1, 1) 1).2.2.1.length) rfl]
    have hr : r = ⟨0, by decide⟩ := Fin.ext (by
      have h := r.isLt
      change (r : ℕ) < 1 at h
      show (r : ℕ) = 0
      omega)
    subst hr
    simp [ratOf]
  · rw [sum_one (n := (oneVar (1, 1) 1).2.2.1.length) rfl]
    simp [ratOf]

/-- With `c = (1)` and `x ∈ {0, 1}` the objective is at most `1 < 2`. -/
private theorem two_infeasible : ¬ PackingIntegerProgrammingFeasible (oneVar (1, 1) 2) := by
  rintro ⟨x, hx, -, hc⟩
  rw [sum_one (n := (oneVar (1, 1) 2).2.2.1.length) rfl] at hc
  change (2 : ℚ) ≤ ratOf (1, 1) * (x ⟨0, by decide⟩ : ℚ) at hc
  rw [show ratOf (1, 1) = 1 by simp [ratOf], one_mul] at hc
  have h1 : (x ⟨0, by decide⟩ : ℚ) ≤ 1 := by exact_mod_cast hx _
  linarith

/-- The decision problem accepts the encoding of `oneVar (1, 1) 1`. -/
example : packingIntegerProgrammingDec (bitEncode (oneVar (1, 1) 1)) = true := by
  have hw : WellFormed (oneVar (1, 1) 1) := by unfold WellFormed; decide
  simp [packingIntegerProgrammingDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `oneVar (1, 1) 2`. -/
example : WellFormed (oneVar (1, 1) 2) ∧
    packingIntegerProgrammingDec (bitEncode (oneVar (1, 1) 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [packingIntegerProgrammingDec, bitDecode_bitEncode, two_infeasible]

/-- Convention: the pair `(p, q)` is `p / q`, and a zero denominator gives `0`. -/
example : ratOf (3, 2) = 3 / 2 ∧ ratOf (1, 0) = 0 := by simp [ratOf]

/-- Malformed: `c₀ = 2 > 1`. The feasibility predicate alone accepts the bound `2`. -/
example : PackingIntegerProgrammingFeasible (oneVar (2, 1) 2) ∧ ¬ WellFormed (oneVar (2, 1) 2) ∧
    packingIntegerProgrammingDec (bitEncode (oneVar (2, 1) 2)) = false := by
  have hw : ¬ WellFormed (oneVar (2, 1) 2) := by unfold WellFormed; decide
  refine ⟨⟨fun _ => 1, fun _ => le_rfl, fun r => ?_, ?_⟩, hw, ?_⟩
  · rw [sum_one (n := (oneVar (2, 1) 2).2.2.1.length) rfl]
    have hr : r = ⟨0, by decide⟩ := Fin.ext (by
      have h := r.isLt
      change (r : ℕ) < 1 at h
      show (r : ℕ) = 0
      omega)
    subst hr
    simp [ratOf]
  · rw [sum_one (n := (oneVar (2, 1) 2).2.2.1.length) rfl]
    simp [ratOf]
  · simp [packingIntegerProgrammingDec, bitDecode_bitEncode, hw]

/-- Malformed: `b₀ = 1 / 2 < 1`, and `K = 0`. -/
example : ¬ WellFormed (([[(1, 1)]], [(1, 2)], [(1, 1)], 1) : PackingIntegerProgrammingInstance) ∧
    ¬ WellFormed (oneVar (1, 1) 0) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : packingIntegerProgrammingDec [true] = false := by
  have h : bitDecode (α := PackingIntegerProgrammingInstance) [true] = none := rfl
  simp [packingIntegerProgrammingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming
