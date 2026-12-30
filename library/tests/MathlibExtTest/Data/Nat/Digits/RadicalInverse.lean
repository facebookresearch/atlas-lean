/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import MathlibExt.Data.Nat.Digits.RadicalInverse

open Nat

example {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    ((b.digits i).mapIdx fun k d ↦ d * b ^ k).sum = i ∧
    (∀ k, (b.digits i).getD k 0 < b) ∧
    (∀ k ≥ (b.digits i).length, (b.digits i).getD k 0 = 0) := by
  refine ⟨eq_mapIdx_digits_sum b i, fun k ↦ ?_, fun _ hk ↦ List.getD_eq_default _ _ hk⟩
  rw [getD_digits i k hb]
  exact mod_lt _ (by omega)

example (b : ℕ) : vanDerCorput b 0 = 0 := radicalInverse_zero b

example (b : ℕ) (i : ℕ+) : vanDerCorputOneBased b i = radicalInverse b (i.val - 1) :=
  Real.OneBasedSequence.equivNat_symm_apply (vanDerCorput b) i

example (b : ℕ) : vanDerCorputOneBased b 1 = 0 := radicalInverse_zero b

example : vanDerCorput 2 6 = 3 / 8 := by
  unfold vanDerCorput
  rw [radicalInverse_eq_sum (by decide), show digits 2 6 = [0, 1, 1] by decide]
  norm_num [Finset.sum_range_succ, List.getD_eq_getElem?_getD]

example : vanDerCorputOneBased 10 121 = 21 / 1000 := by
  change radicalInverse 10 120 = _
  norm_num [radicalInverse, show reverseDigits 10 120 = 21 by decide,
    show (digits 10 120).length = 3 by decide]

example (i : ℕ) : vanDerCorputOneBased 3 i.succPNat ∈ Set.Ico (0 : ℝ) 1 := by
  rw [vanDerCorputOneBased_succ]
  exact radicalInverse_mem_Ico (by decide) i

example {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    (∑' k, ((b.digits i).getD k 0 : ℝ) / (b : ℝ) ^ (k + 1)) = vanDerCorput b i :=
  (hasSum_radicalInverse hb i).tsum_eq
