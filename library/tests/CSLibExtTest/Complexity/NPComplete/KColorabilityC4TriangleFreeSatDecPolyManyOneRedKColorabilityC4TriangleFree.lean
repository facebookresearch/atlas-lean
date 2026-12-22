/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KColorabilityC4TriangleFreeSatDecPolyManyOneRedKColorabilityC4TriangleFree

/-!
# Tests for the reduction to coloring graphs without short cycles

One reduction witness is tested on a satisfiable two-variable formula, contradictory unit
clauses, and an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace KColorabilityC4TriangleFreeSatDecPolyManyOneRedKColorabilityC4TriangleFree

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

private def positive : CNF := [[(0, true), (1, false)], [(1, true)]]

private def negative : CNF := [[(0, true)], [(0, false)]]

private theorem positive_sat : satDec (encodeCNF positive) = true := by
  have hs : CNFSat positive := by
    refine ⟨fun _ => true, ?_⟩
    simp [positive]
  exact ite_eq_left ⟨positive, rfl, hs⟩

private theorem negative_sat : satDec (encodeCNF negative) = false := by
  have hn : ¬ CNFSat negative := by
    rintro ⟨v, h⟩
    have ht : v 0 = true := by simpa using h [(0, true)] (by simp [negative])
    have hf : v 0 = false := by simpa using h [(0, false)] (by simp [negative])
    exact Bool.noConfusion (ht.symm.trans hf)
  have hm : encodeCNF negative ∉ SATLang := by
    rintro ⟨φ, he, hs⟩
    exact hn (encodeCNF_injective he ▸ hs)
  exact ite_eq_right hm

private theorem invalid_sat : satDec [] = false := by
  have hm : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    have h := congrArg List.length he
    simp [encodeCNF] at h
  exact ite_eq_right hm

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    kColorabilityC4TriangleFreeDec (f (encodeCNF positive)) = true ∧
    kColorabilityC4TriangleFreeDec (f (encodeCNF negative)) = false ∧
    kColorabilityC4TriangleFreeDec (f []) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_kColorabilityC4TriangleFree
  exact ⟨f, hp, (he _).symm.trans positive_sat, (he _).symm.trans negative_sat,
    (he _).symm.trans invalid_sat⟩

end KColorabilityC4TriangleFreeSatDecPolyManyOneRedKColorabilityC4TriangleFree
end CSLibExtTest.Complexity.NPComplete
