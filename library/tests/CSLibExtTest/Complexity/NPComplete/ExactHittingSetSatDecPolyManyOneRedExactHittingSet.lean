/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT-to-exact-hitting-set reduction

One polynomial-time map accepts a satisfiable two-variable formula, rejects contradictory unit
clauses, and rejects a malformed SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    exactHittingSetDec (f (encodeCNF [[(0, true), (1, true)], [(0, false), (1, true)]])) = true ∧
    exactHittingSetDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    exactHittingSetDec (f []) = false := by
  obtain ⟨f, hf, preserves⟩ := satDec_polyManyOneRed_exactHittingSet
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← preserves, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← preserves, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨assignment, satisfies⟩
    have hp := satisfies [(0, true)] (by simp)
    have hn := satisfies [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
    obtain ⟨x, b, ⟨rfl, rfl⟩, hp⟩ := hp
    obtain ⟨y, b, ⟨rfl, rfl⟩, hn⟩ := hn
    exact Bool.noConfusion (hp.symm.trans hn)
  · rw [← preserves]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
