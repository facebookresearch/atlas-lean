/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete

/-!
Tests for `CSLibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete`: the three problems
reduce to each other and are decided correctly on small formulas and structures.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete
open Cslib.Complexity.Classes Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding

/-- Satisfiability is in PSPACE, so it reduces to validity. -/
example : Cslib.CookLevin.PolyManyOneRed linearMuSatDec linearMuValidDec :=
  linear_mu_calculus_pspace_complete.2.1.2 _ linear_mu_calculus_pspace_complete.1.1

/-- Validity is in PSPACE, so it reduces to model checking. -/
example : Cslib.CookLevin.PolyManyOneRed linearMuValidDec linearMuModelCheckDec :=
  linear_mu_calculus_pspace_complete.2.2.2 _ linear_mu_calculus_pspace_complete.2.1.1

/-- Model checking is in PSPACE, so it reduces to satisfiability. -/
example : Cslib.CookLevin.PolyManyOneRed linearMuModelCheckDec linearMuSatDec :=
  linear_mu_calculus_pspace_complete.1.2 _ linear_mu_calculus_pspace_complete.2.2.1

/-- The formula `p` is satisfiable. -/
example : linearMuSatDec (bitEncode (linearMuTokens (.atom 0))) = true := by
  simp only [linearMuSatDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_left ⟨trivial, fun _ _ => True, 0, trivial⟩

/-- The formula `p` is not valid: it fails on the word where `p` never holds. -/
example : linearMuValidDec (bitEncode (linearMuTokens (.atom 0))) = false := by
  simp only [linearMuValidDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_right fun h => h.2 (fun _ _ => False) 0

/-- The formula `ν X. next X` is valid. -/
example : linearMuValidDec (bitEncode (linearMuTokens (.nu (.next (.var 0))))) = true := by
  simp only [linearMuValidDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_left ⟨Nat.one_pos, fun _ _ => ⟨fun _ => True, fun _ _ => trivial, trivial⟩⟩

/-- The formula `μ X. next X` is not satisfiable. -/
example : linearMuSatDec (bitEncode (linearMuTokens (.mu (.next (.var 0))))) = false := by
  simp only [linearMuSatDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_right fun ⟨_, _, _, h⟩ => h (fun _ => False) fun _ h => h

/-- The variable `X` alone is not closed, so its token list is a no-instance. -/
example : linearMuSatDec (bitEncode (linearMuTokens (.var 0))) = false := by
  simp only [linearMuSatDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_right fun h => Nat.lt_irrefl 0 h.1

/-- On the cycle `0 → 1 → 0` with `p` true at `1` only, every path from `0` satisfies `next p`. -/
private theorem cycle_next : linearMuModelCheck [(0, 1), (1, 0)]
    (fun w a => a ∈ [[], [0]].getD w []) 0 (.next (.atom 0)) := by
  rintro π ⟨h0, h⟩
  have h1 := h 0
  rw [h0] at h1
  have h2 : π 1 = 1 := by simpa using h1
  simp [h2]

/-- On the same cycle, `p` fails at the start world. -/
private theorem cycle_start : ¬ linearMuModelCheck [(0, 1), (1, 0)]
    (fun w a => a ∈ [[], [0]].getD w []) 0 (.atom 0) := by
  intro h
  have h1 := h (fun t => t % 2) ⟨rfl, fun t => by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod]⟩
  simp at h1

/-- The bitstring coding the cycle with `next p` is a yes-instance of model checking. -/
example : linearMuModelCheckDec (bitEncode (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ)
    (2, [(0, 1), (1, 0)], [[], [0]], 0, linearMuTokens (.next (.atom 0)))) = true := by
  simp only [linearMuModelCheckDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_left ⟨trivial, by decide, by decide, by decide, cycle_next⟩

/-- The bitstring coding the cycle with `p` is a no-instance of model checking. -/
example : linearMuModelCheckDec (bitEncode (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ)
    (2, [(0, 1), (1, 0)], [[], [0]], 0, linearMuTokens (.atom 0))) = false := by
  simp only [linearMuModelCheckDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_right fun h => cycle_start h.2.2.2.2

/-- A structure with a world that has no successor is a no-instance, whatever the formula. -/
example : linearMuModelCheckDec (bitEncode (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ)
    (2, [(0, 1)], [[], [0]], 0, linearMuTokens .top)) = false := by
  simp only [linearMuModelCheckDec, bitDecode_bitEncode, linearMuDecodeList_tokens]
  exact ite_eq_right fun h => absurd (h.2.2.2.1 1 (by decide)) (by decide)

end CSLibExtTest.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete
