/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OrientedRadiusSatDecPolyManyOneRedOrientedRadius
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases of the reduction to ORIENTED RADIUS -/

open MetaMathlibExt.Complexity.NPComplete.OrientedRadius
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The empty conjunction, a single empty disjunction, and an undecodable word must all
-- be handled by the same polynomial-time map.
example : ∃ g : List Bool → List Bool, Cslib.Complexity.IsPolyTime g ∧
    orientedRadiusDec (g (encodeCNF [])) = true ∧
    orientedRadiusDec (g (encodeCNF [[]])) = false ∧ orientedRadiusDec (g []) = false := by
  obtain ⟨g, hg, eq⟩ := satDec_polyManyOneRed_orientedRadius
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [← eq, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← eq, Bool.eq_false_iff]
    intro h
    obtain ⟨_, hv⟩ := (satDec_encodeCNF _).mp h
    obtain ⟨_, _, he, _⟩ := hv [] (by simp)
    exact List.not_mem_nil he
  · rw [← eq]
    exact satDec_of_decodeCNF_eq_none (by decide)
