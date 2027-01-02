/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec chordalBipartiteHamiltonianCircuitDec :=
  satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit

/-- Hardness for NP follows, whether or not the problem belongs to NP. -/
example : Cslib.Complexity.NPHard chordalBipartiteHamiltonianCircuitDec :=
  .of_polyManyOneRed cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit

/-- The empty formula goes to a yes-instance on eight vertices. -/
example : (target []).1 = 8 ∧
    chordalBipartiteHamiltonianCircuitDec (bitEncode (target [])) = true := by
  refine ⟨rfl, ?_⟩
  simp only [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (target_correct (by simp)).mpr ⟨fun _ => true, by simp⟩

/-- One positive clause on one variable goes to a yes-instance on 96 vertices. -/
example : (target [[(5, true), (5, true), (5, true)]]).1 = 96 ∧
    chordalBipartiteHamiltonianCircuitDec
      (bitEncode (target [[(5, true), (5, true), (5, true)]])) = true := by
  refine ⟨rfl, ?_⟩
  simp only [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (target_correct (by simp)).mpr ⟨fun _ => true, by simp⟩

/-- Adding the opposite clause goes to a no-instance, whose graph is still chordal bipartite. -/
example : WellFormed (target [[(5, true), (5, true), (5, true)], [(5, false), (5, false),
      (5, false)]]) ∧
    ¬ HamiltonianCycleUndirectedFeasible (target [[(5, true), (5, true), (5, true)],
      [(5, false), (5, false), (5, false)]]) := by
  refine ⟨target_chordalBipartite _, fun h => ?_⟩
  obtain ⟨g, hg⟩ := (target_correct (by simp)).mp ⟨target_chordalBipartite _, h⟩
  simp at hg

/-- A clause that is not monotone goes to a malformed graph. -/
example : reduce (3, [[(0, true), (1, false), (2, true)]]) = (0, []) := by decide

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
