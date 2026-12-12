/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetPlanarMaxDegreeThreeDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetPlanarMaxDegreeThreeDec, bitDecode_bitEncode]

/-- A single vertex dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) :
    DominatingSet.DominatingSetFeasible ((1, es, 1) : DominatingSet.DominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ DominatingSet.DominatingSetFeasible ((2, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

open Classical in
/-- A graph without edges has every degree `0`. -/
private theorem degree_nil (n K : ℕ) (v : Fin n) : (DominatingSet.Graph ((n, [], K) : DominatingSet.DominatingSetInstance)).degree v = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hw)

/-- A graph without edges is planar, with its vertices on the x-axis. -/
private theorem isPlanar_nil (n K : ℕ) : (DominatingSet.Graph ((n, [], K) : DominatingSet.DominatingSetInstance)).IsPlanar :=
  Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => Fin.ext (by simpa using congrArg Prod.fst h),
    fun v w h => by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h, fun v w x y h => by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

/-- A single vertex dominates itself. -/
example : dominatingSetPlanarMaxDegreeThreeDec (bitEncode ((1, [], 1) : DominatingSet.DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, isPlanar_nil _ _, fun v => by rw [degree_nil]; omega⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : DominatingSet.DominatingSetInstance) ∧
      dominatingSetPlanarMaxDegreeThreeDec (bitEncode ((2, [], 1) : DominatingSet.DominatingSetInstance)) = false :=
  ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide, isPlanar_nil _ _, fun v => by rw [degree_nil]; omega⟩, by simp [dominatingSetPlanarMaxDegreeThreeDec, bitDecode_bitEncode, infeasible_two]⟩

/-- The bound `0` is malformed. -/
example : dominatingSetPlanarMaxDegreeThreeDec (bitEncode ((1, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.1 (by decide)
  simp [dominatingSetPlanarMaxDegreeThreeDec, bitDecode_bitEncode, hw]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : DominatingSet.DominatingSetInstance) :=
  fun h => absurd h.1 (by unfold DominatingSet.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetPlanarMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetPlanarMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree
