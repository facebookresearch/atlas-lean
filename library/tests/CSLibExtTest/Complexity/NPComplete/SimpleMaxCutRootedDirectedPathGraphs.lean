/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for SIMPLE MAX CUT on rooted directed path graphs

The examples test a satisfiable implication, an unsatisfiable implication with fixed endpoint
values, and an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs

private def implication : CNF := [[(2, true)], [(2, false), (4, true)]]

private def impossibleImplication : CNF := implication ++ [[(4, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutRootedDirectedPathGraphsDec (f (encodeCNF implication)) = true ∧
    simpleMaxCutRootedDirectedPathGraphsDec (f (encodeCNF impossibleImplication)) = false ∧
    simpleMaxCutRootedDirectedPathGraphsDec (f [true]) = false := by
  obtain ⟨f, hf, preserve⟩ := satDec_polyManyOneRed_simpleMaxCutRootedDirectedPathGraphs
  refine ⟨f, hf, ?_⟩
  rw [← preserve, ← preserve, ← preserve]
  refine ⟨?_, ?_, satDec_of_decodeCNF_eq_none (x := [true]) (by decide)⟩
  · rw [satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp [implication] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by decide, rfl⟩
    · exact ⟨4, true, by decide, rfl⟩
  · simp only [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₂ := hv [(2, true)] (by simp [impossibleImplication, implication])
    have h₄ := hv [(4, false)] (by simp [impossibleImplication, implication])
    have hi := hv [(2, false), (4, true)] (by simp [impossibleImplication, implication])
    simp at h₂ h₄ hi
    grind

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
