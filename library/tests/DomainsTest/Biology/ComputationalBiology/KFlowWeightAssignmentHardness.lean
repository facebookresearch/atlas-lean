/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases for the SAT reduction to k-Flow Weight Assignment

One reduction must distinguish an empty conjunction from an empty clause and reject every
undecodable input.
-/

namespace DomainsTest.Biology.ComputationalBiology.KFlowWeightAssignmentHardness

open Domains.Biology.ComputationalBiology.FlowDecomposition
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    kfwaDec (f (encodeCNF [])) = true ∧ kfwaDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → kfwaDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kfwaDec
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hsat
    simpa using hv [] (by simp)

end DomainsTest.Biology.ComputationalBiology.KFlowWeightAssignmentHardness
