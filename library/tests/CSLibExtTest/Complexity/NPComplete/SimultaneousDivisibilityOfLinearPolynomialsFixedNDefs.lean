/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedNDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (n : ℕ) (i : SimultaneousDivisibilityInstance) :
    simultaneousDivisibilityFixedNDec n (bitEncode i) = true ↔
      WellFormed n i ∧ SimultaneousDivisibilityFeasible i := by
  simp [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode]

/-- `linearValue` evaluates `v[0] + v[1] x₁`: here `3 + 2 · 5 = 13`. -/
example : linearValue [3, 2] (fun _ : Fin 1 => 5) = 13 := by
  simp [linearValue]

/-- A missing coefficient reads as `0`: `linearValue [3]` is `3` whatever `x₁` is. -/
example : linearValue [3] (fun _ : Fin 1 => 5) = 3 := by
  simp [linearValue]

/-- `1 + x₁` divides `2 + 2x₁` (at `x₁ = 1`): accepted with one divisibility. -/
example : simultaneousDivisibilityFixedNDec 1
    (bitEncode ((1, [([1, 1], [2, 2])]) : SimultaneousDivisibilityInstance)) = true := by
  have hw : WellFormed 1 ((1, [([1, 1], [2, 2])]) : SimultaneousDivisibilityInstance) := by
    unfold WellFormed; decide
  have hf : SimultaneousDivisibilityFeasible ((1, [([1, 1], [2, 2])])) := by
    refine ⟨fun _ => 1, fun _ => Nat.one_pos, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    simp [linearValue]
  simp [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode, hw, hf]

/-- `2 + 2x₁` is even and `1 + 2x₁` is odd, so the first never divides the second. -/
private theorem parity_infeasible :
    ¬ SimultaneousDivisibilityFeasible ((1, [([2, 2], [1, 2])])) := by
  rintro ⟨x, -, h⟩
  have hd := h _ (List.mem_singleton_self _)
  simp only [linearValue, Fin.sum_univ_one, List.getD_cons_zero, List.getD_cons_succ,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod] at hd
  have h2 : 2 ∣ 1 + 2 * x 0 := (show 2 ∣ 2 + 2 * x 0 from ⟨1 + x 0, by omega⟩).trans hd
  omega

/-- The decision problem rejects the well-formed instance `(2 + 2x₁) ∣ (1 + 2x₁)`. -/
example : WellFormed 1 ((1, [([2, 2], [1, 2])]) : SimultaneousDivisibilityInstance) ∧
    simultaneousDivisibilityFixedNDec 1
      (bitEncode ((1, [([2, 2], [1, 2])]) : SimultaneousDivisibilityInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [simultaneousDivisibilityFixedNDec, bitDecode_bitEncode, parity_infeasible]⟩

/-- The number of divisibilities is fixed: the one-pair instance is malformed for `n = 2`,
although it is feasible. -/
example : ¬ WellFormed 2 ((1, [([1, 1], [2, 2])]) : SimultaneousDivisibilityInstance) := by
  unfold WellFormed; decide

/-- A zero coefficient is malformed, although `x₁ ∣ x₁` holds. -/
example : SimultaneousDivisibilityFeasible ((1, [([0, 1], [0, 1])])) ∧
    ¬ WellFormed 1 ((1, [([0, 1], [0, 1])]) : SimultaneousDivisibilityInstance) := by
  refine ⟨⟨fun _ => 1, fun _ => Nat.one_pos, fun p hp => ?_⟩, by unfold WellFormed; decide⟩
  simp only [List.mem_singleton] at hp
  subst hp
  exact dvd_rfl

/-- A vector with too few entries is malformed. -/
example : ¬ WellFormed 1 ((1, [([1], [2, 2])]) : SimultaneousDivisibilityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (n : ℕ) : simultaneousDivisibilityFixedNDec n [true] = false := by
  have h : bitDecode (α := SimultaneousDivisibilityInstance) [true] = none := rfl
  simp [simultaneousDivisibilityFixedNDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN
