/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxCardinalitySMTISatDecPolyManyOneRedMaxCardinalitySMTI
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction to MAX CARDINALITY SMTI

The examples derive the encoded-formula characterization from the reduction and check
that one polynomial-time map maps to a yes-instance for a satisfiable formula and maps to a no-instance for a contradictory one.
Preference checks distinguish strict preference from indifference within a tie.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MaxCardinalitySMTISatDecPolyManyOneRedMaxCardinalitySMTI

open MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ φ : CNF, maxCardinalitySMTIDec (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxCardinalitySMTI
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← h]
  exact Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF φ

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxCardinalitySMTIDec (f (encodeCNF [[(0, true)]])) = true ∧
    maxCardinalitySMTIDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxCardinalitySMTI
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
    obtain ⟨x, b, ⟨rfl, rfl⟩, hp⟩ := hp
    obtain ⟨x, b, ⟨rfl, rfl⟩, hn⟩ := hn
    exact Bool.noConfusion (hp.symm.trans hn)

example : Acceptable [[4], [1, 2], [0]] 2 := by
  exact ⟨[1, 2], by simp, by simp⟩

example : StrictlyPrefers [[4], [1, 2], [0]] 1 0 := by
  constructor
  · exact ⟨[1, 2], by simp, by simp⟩
  · decide

example : ¬ StrictlyPrefers [[4], [1, 2], [0]] 1 2 := by
  intro h
  have : tieIndex [[4], [1, 2], [0]] 1 = tieIndex [[4], [1, 2], [0]] 2 := by decide
  exact Nat.lt_irrefl _ (this ▸ h.2)

end MaxCardinalitySMTISatDecPolyManyOneRedMaxCardinalitySMTI
end CSLibExtTest.Complexity.NPComplete
