/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Herugolf
import CSLibExt.Complexity.NPComplete.HerugolfMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Herugolf completeness

Check a single reduction on consistent and conflicting unit clauses and a truncated header.
Compose Cook–Levin with the SAT reduction and use the Herugolf verifier for membership.
-/

namespace CSLibExtTest.Complexity.NPComplete.Herugolf

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.Herugolf
open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    herugolfDec (f (encodeCNF [[(2, true)], [(3, false)]])) = true ∧
    herugolfDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    herugolfDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_herugolf
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 2), ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨3, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp : v 2 = true := by simpa [and_assoc] using hv [(2, true)] (by simp)
    have hn : v 2 = false := by simpa [and_assoc] using hv [(2, false)] (by simp)
    exact Bool.false_ne_true (hn.symm.trans hp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : NPComplete herugolfDec :=
  NPComplete.mk herugolf_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_herugolf)

end CSLibExtTest.Complexity.NPComplete.Herugolf
