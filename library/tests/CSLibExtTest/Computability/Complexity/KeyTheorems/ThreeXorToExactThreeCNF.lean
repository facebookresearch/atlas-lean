/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

open MetaMathlibExt.BitstringEncoding MaxThreeSATMAXSNPComplete

/-- Repeated equations count twice, and the opposite parity loses exactly one clause. -/
example : satisfiedCount (xorSysCNF [⟨0, 1, 2, true⟩, ⟨0, 1, 2, true⟩, ⟨0, 1, 2, false⟩])
    [false, true, false] = 11 := by decide

/-- An empty assignment reads as three false bits, so the odd equation loses one clause. -/
example : max3SATVal (bitEncode ([false, false, false], xorSysCNF [⟨0, 1, 2, true⟩])) [] = 3 := by
  obtain ⟨_, _, _, _, _, hval, _⟩ := three_xor_to_exact_three_cnf_gadget [⟨0, 1, 2, true⟩] 3
    (by simp) (by simp) (by simp)
  rw [hval _ _ _ (bitDecode_bitEncode _) rfl (Nat.zero_le _)]
  rfl

/-- Opposite equations on a single triple give optimum fractions `1/2` and `7/8`. -/
example : cnfOptVal (xorSysCNF [⟨0, 1, 2, false⟩, ⟨0, 1, 2, true⟩]) 3 / 8 = 7 / 8 := by
  let S : List XorConstraint := [⟨0, 1, 2, false⟩, ⟨0, 1, 2, true⟩]
  have h : ∀ σ : Fin 3 → Bool, xorSysSatCount S (List.ofFn σ) = 1 := by decide
  have hopt : xorSysOpt S 3 = 1 := by
    simp only [xorSysOpt, h, Nat.cast_one, Finset.image_const Finset.univ_nonempty,
      Finset.max'_singleton]
  obtain ⟨_, _, _, _, _, _, _, hv⟩ := three_xor_to_exact_three_cnf_gadget S 3
    (by simp [S]) (by simp [S]) (by simp [S])
  rw [hopt] at hv
  norm_num [S] at hv
  rw [hv]

end MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
