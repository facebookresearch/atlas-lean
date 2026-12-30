/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShisenShoSatDecPolyManyOneRedShisenSho
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to Generalized Shisen-Sho

The same map handles the empty conjunction, an empty clause, repeated literals,
and a string that cannot be decoded as a formula.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ShisenSho

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    shisenShoDec (f (encodeCNF [])) = true ∧
    shisenShoDec (f (encodeCNF [[]])) = false ∧
    shisenShoDec (f (encodeCNF [[(0, true), (0, true), (0, true)]])) = true ∧
    shisenShoDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_shisenSho
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
