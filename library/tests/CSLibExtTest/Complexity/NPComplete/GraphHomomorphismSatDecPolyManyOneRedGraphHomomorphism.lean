/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphHomomorphismSatDecPolyManyOneRedGraphHomomorphism
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT to graph homomorphism reduction
-/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    graphHomomorphismDec (f (encodeCNF [[(7, true)], [(3, false), (7, false)]])) = true ∧
    graphHomomorphismDec (f (encodeCNF [[(7, true)], [(7, false)]])) = false ∧
    graphHomomorphismDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphHomomorphism
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => i == 7, ?_⟩
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact ⟨7, true, by simp, rfl⟩
    · obtain rfl := List.mem_singleton.mp hC
      exact ⟨3, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht : v 7 = true := by simpa using hv [(7, true)] (by simp)
    have hf' : v 7 = false := by simpa using hv [(7, false)] (by simp)
    exact Bool.noConfusion (ht.symm.trans hf')
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)
