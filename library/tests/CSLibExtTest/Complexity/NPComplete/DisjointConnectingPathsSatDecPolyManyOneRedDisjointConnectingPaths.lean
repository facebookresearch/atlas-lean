/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsSatDecPolyManyOneRedDisjointConnectingPaths
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Repeated clauses, inconsistent units and malformed input to the reduction -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    disjointConnectingPathsDec (f (encodeCNF [[(2, true)], [(2, true)]])) = true ∧
    disjointConnectingPathsDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    disjointConnectingPathsDec (f []) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_disjointConnectingPaths
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ⟨2, true, ?_, rfl⟩⟩
    simp at hC
    simp [hC]
  · rw [← correct, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(2, true)] (by simp)
    have hn := hv [(2, false)] (by simp)
    simp at hp hn
    simp [hp] at hn
  · rw [← correct]
    exact satDec_of_decodeCNF_eq_none rfl
