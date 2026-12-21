/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionMemNP

/-!
# Certificate bounds for no-wait unit open shop

With no jobs, the machine count is not bounded by the number of listed operations. Test that the
same verifier accepts every positive count, including a noncanonical encoding, but rejects zero.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

private def emptyShop (m : ℕ) : UnitFlowShopPrecedenceMakespanInstance := (m, [], [], 0)

private theorem emptyShop_iff (m : ℕ) :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode (emptyShop m)) = true ↔ 0 < m := by
  simp only [unitOpenShopNoWaitPrecedenceTotalCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun h => h.1.1, fun hm => ⟨?_, fun _ _ => 0, ?_, ?_, ?_⟩⟩
  · simp [emptyShop, WellFormed, UnitJobs, PrecWellFormed, hm]
  · exact ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  · exact fun j => Fin.elim0 j
  · exact le_of_eq (Finset.sum_eq_zero fun j _ => Fin.elim0 j)

-- The payload `[false]` decodes as two, rather than using its canonical `[false, true]`.
private def raw : List Bool := [true, false, false, false, false]

example : raw ≠ bitEncode (emptyShop 2) := by decide

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∀ m, (∃ w : List Bool, w.length ≤ p.eval (bitEncode (emptyShop m)).length ∧
      v (bitEncode (emptyShop m), w) = true) ↔ 0 < m) ∧
    ∃ w : List Bool, w.length ≤ p.eval raw.length ∧ v (raw, w) = true := by
  obtain ⟨p, v, hv, h⟩ := unitOpenShopNoWaitPrecedenceTotalCompletion_mem_NP
  refine ⟨p, v, hv, fun m => (h _).symm.trans (emptyShop_iff m), (h raw).mp ?_⟩
  have hd : bitDecode raw = some (emptyShop 2) := by decide
  rw [← (emptyShop_iff 2).mpr (by decide)]
  simp only [unitOpenShopNoWaitPrecedenceTotalCompletionDec, hd, bitDecode_bitEncode]

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionMemNP
