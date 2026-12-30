/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite

/-! # Decision-language tests for perfect elimination bipartite treewidth -/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

example : treewidthPerfectEliminationBipartiteDec [] = false := rfl

open Cslib.CookLevin

private def positive : CNF := [[(0, false), (1, true)], [(0, true)]]
private def negative : CNF := [[(0, false)], [(0, true)]]

private theorem positive_sat : CNFSat positive := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨1, true, by simp, rfl⟩
  · exact ⟨0, true, by simp, rfl⟩

private theorem negative_unsat : ¬ CNFSat negative := by
  rintro ⟨v, hv⟩
  have one (b : Bool) : v 0 = b := by
    have hm : [(0, b)] ∈ negative := by cases b <;> simp [negative]
    obtain ⟨i, a, ha, he⟩ := hv _ hm
    have hp : (i, a) = (0, b) := List.mem_singleton.mp ha
    exact (congrArg (fun x : ℕ × Bool => v x.1) hp).symm.trans
      (he.trans (congrArg Prod.snd hp))
  exact Bool.false_ne_true ((one false).symm.trans (one true))

example : ∃ f : List Bool → List Bool,
    treewidthPerfectEliminationBipartiteDec (f (encodeCNF positive)) = true ∧
    treewidthPerfectEliminationBipartiteDec (f (encodeCNF negative)) = false ∧
    treewidthPerfectEliminationBipartiteDec (f []) = false := by
  obtain ⟨f, _, hf⟩ := satDec_polyManyOneRed_treewidthPerfectEliminationBipartite
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← hf]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr positive_sat
  · rw [← hf]
    exact Bool.eq_false_iff.mpr (fun h =>
      negative_unsat ((Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h))
  · rw [← hf]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite
end CSLibExtTest.Complexity.NPComplete
