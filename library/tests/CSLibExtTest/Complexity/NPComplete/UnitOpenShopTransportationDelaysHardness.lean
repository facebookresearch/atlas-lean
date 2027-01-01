/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- A single residue supports two four-item bins, one per starting machine. -/
example : UnitOpenShopTransportationDelaysFeasible (buildShop 1 0 (List.replicate 8 0)) := by
  apply (buildShop_iff (by decide) (by decide) (by decide)).mpr
  exact ⟨fun i => if i.val < 4 then 0 else 1, by decide, by decide⟩

/-- The total is correct but the item of size two cannot fit either bin. -/
example : ¬ UnitOpenShopTransportationDelaysFeasible (buildShop 1 1 [2, 0, 0, 0, 0, 0, 0, 0]) := by
  rw [buildShop_iff (by decide) (by decide) (by decide)]
  rintro ⟨bin, _, total⟩
  specialize total (bin 0)
  have le := Finset.single_le_sum (f := [2, 0, 0, 0, 0, 0, 0, 0].get)
    (fun i _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩ :
      0 ∈ Finset.univ.filter (fun i => bin i = bin 0))
  rw [total] at le
  exact absurd le (by decide)

/-- The same map handles the empty conjunction, an empty clause, and a malformed input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitOpenShopTransportationDelaysDec (f (encodeCNF [])) = true ∧
    unitOpenShopTransportationDelaysDec (f (encodeCNF [[]])) = false ∧
    unitOpenShopTransportationDelaysDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitOpenShopTransportationDelays
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
