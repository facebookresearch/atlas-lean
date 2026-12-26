/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KSupplierKSupplierMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# K-SUPPLIER verifier tests

Only the first vertex fits the budget. Serving the second from it has weighted distance six.
-/

namespace CSLibExtTest.Complexity.NPComplete.KSupplierKSupplierMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KSupplier

private def two (k : ℕ) : KSupplierInstance :=
  (2, [[0, 2], [2, 0]], [3, 5], [1, 3], 3, k)

private theorem accepted : kSupplierDec (bitEncode (two 6)) = true := by
  classical
  simp only [kSupplierDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, {0}, ?_, ?_, ?_⟩
  · simp [WellFormed, two, distance, Nat.forall_lt_succ_right]
  · simp [two]
  · simp [two]
  · simp [two, distance, Nat.forall_lt_succ_right]

private theorem rejected : kSupplierDec (bitEncode (two 5)) = false := by
  classical
  simp only [kSupplierDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hs, hc, hd⟩
  obtain ⟨s, h, hdist⟩ := hd 1 (by decide)
  have hcost := (Finset.single_le_sum (f := fun j => (two 5).2.2.1.getD j 0)
    (fun _ _ => Nat.zero_le _) h).trans hc
  have hlt : s < 2 := hs s h
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · exact absurd hdist (by decide)
  · exact absurd hcost (by decide)

-- The same polynomial-time verifier must accept a short witness at the threshold
-- and reject every short witness below it, including on undecodable input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (two 6)).length ∧
      R (bitEncode (two 6), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (two 5)).length →
      R (bitEncode (two 5), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, ht, h⟩ := kSupplier_mem_NP
  refine ⟨p, R, ht, (h _).mp accepted, ?_, ?_⟩
  · intro w hw
    exact Bool.eq_false_iff.mpr fun hr => by
      have := (h _).mpr ⟨w, hw, hr⟩
      simp [rejected] at this
  · intro w hw
    exact Bool.eq_false_iff.mpr fun hr => by
      have hv := (h []).mpr ⟨w, hw, hr⟩
      have hn : bitDecode (α := KSupplierInstance) [] = none := rfl
      simp [kSupplierDec, hn] at hv

end CSLibExtTest.Complexity.NPComplete.KSupplierKSupplierMemNP
