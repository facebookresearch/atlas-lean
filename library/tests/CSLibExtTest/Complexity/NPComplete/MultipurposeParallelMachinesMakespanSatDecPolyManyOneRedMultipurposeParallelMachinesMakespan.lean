/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanSatDecPolyManyOneRedMultipurposeParallelMachinesMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # A single reduction distinguishes opposite decisions on unit clauses. -/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  MultipurposeParallelMachinesMakespanSatDecPolyManyOneRedMultipurposeParallelMachinesMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipurposeParallelMachinesMakespanDec (f (encodeCNF [[(3, true)]])) = true ∧
    multipurposeParallelMachinesMakespanDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    multipurposeParallelMachinesMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_multipurposeParallelMachinesMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    obtain rfl := List.mem_singleton.mp hC
    exact ⟨3, true, by simp, rfl⟩
  · rw [← correct, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have forced (b : Bool) (hb : [(3, b)] ∈ [[(3, true)], [(3, false)]]) : v 3 = b := by
      obtain ⟨x, c, h, e⟩ := hv _ hb
      cases List.mem_singleton.mp h
      exact e
    exact Bool.noConfusion ((forced true (by simp)).symm.trans (forced false (by simp)))
  · rw [← correct]
    exact satDec_of_decodeCNF_eq_none rfl

end MultipurposeParallelMachinesMakespanSatDecPolyManyOneRedMultipurposeParallelMachinesMakespan
end CSLibExtTest.Complexity.NPComplete
