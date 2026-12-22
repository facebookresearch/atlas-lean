/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

/-- With no jobs the zero deadline suffices for any positive binary machine count. -/
private theorem empty_accepts (m : ℕ) (hm : 0 < m) :
    unitOpenShopNoWaitPrecedenceMakespanDec
      (bitEncode ((m, [], [], 0) : UnitFlowShopPrecedenceMakespanInstance)) = true := by
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨hm, by simp [UnitJobs], by simp, fun j => Fin.elim0 j⟩,
    fun _ _ => 0, ⟨fun _ => ?_, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩,
    fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
  intro j
  exact Fin.elim0 j

/-- The same verifier covers empty job lists but cannot certify a self-precedence arc. -/
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∀ m : ℕ, 0 < m →
      let x := bitEncode ((m, [], [], 0) : UnitFlowShopPrecedenceMakespanInstance)
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ v (x, w) = true) ∧
    (let x := bitEncode ((1, [[1]], [(0, 0)], 1) : UnitFlowShopPrecedenceMakespanInstance)
     ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ v (x, w) = true) := by
  obtain ⟨p, v, hv, spec⟩ := unitOpenShopNoWaitPrecedenceMakespan_mem_NP
  refine ⟨p, v, hv, fun m hm => (spec _).mp (empty_accepts m hm), ?_⟩
  dsimp only
  rw [← spec]
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨hw, -⟩
  exact hw.2.2.2 ⟨0, by decide⟩ (.single (by simp [Prec]))

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan
