/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Unit planar multicenter: a midpoint and a rejected edge length -/

namespace CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
  (MinMaxMulticenterInstance Graph edgeLength walkLength weight)
open MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree

example : minMaxMulticenterUnitPlanarDegreeThreeDec ∈ Cslib.Complexity.NP :=
  minMaxMulticenterUnitPlanarDegreeThree_mem_NP

private abbrev link (d : ℕ) : MinMaxMulticenterInstance :=
  (2, [(1, 0, d)], [1, 1], 1, 1, 2)

-- A single center halfway along a unit edge covers both vertices at radius 1/2.
example : minMaxMulticenterUnitPlanarDegreeThreeDec (bitEncode (link 1)) = true := by
  classical
  simp only [minMaxMulticenterUnitPlanarDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have adj : (Graph (link 1)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, link]
  have len : edgeLength (link 1) s(0, 1) = 1 := by decide
  have wf : MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter.WellFormed (link 1) := by
    unfold MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter.WellFormed
    decide
  refine ⟨⟨wf, by decide, by decide, ?_, ?_⟩,
    {(0, 1, 1 / 2)}, by simp [link], ?_, ?_⟩
  · refine Or.inr ⟨fun v => (v.val, 0), fun a b h => Fin.ext (Nat.cast_injective (R := ℝ)
      (congrArg Prod.fst h)), fun a b e h => e.ne (Fin.ext (Nat.cast_injective (R := ℝ)
      (congrArg Prod.fst h))), ?_⟩
    intro a b c d e f h
    have ha := e.ne
    have hc := f.ne
    change Fin 2 at a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [Set.pair_comm]
  · intro v
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [link])
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact .inr ⟨adj, by norm_num, by simp [len]; norm_num⟩
  · intro v
    refine ⟨_, Finset.mem_singleton_self _, 1 / 2, ?_, ?_⟩
    · change Fin 2 at v
      fin_cases v
      · exact .inl ⟨.nil, by simp [walkLength]⟩
      · exact .inr ⟨.nil, by simp [walkLength, len]; norm_num⟩
    · have h : weight (link 1) v = 1 := by revert v; decide
      simp [h, link]

-- A zero-length edge meets the distance bound but violates the unit-length restriction.
example : minMaxMulticenterUnitPlanarDegreeThreeDec (bitEncode (link 0)) = false := by
  simp [minMaxMulticenterUnitPlanarDegreeThreeDec, WellFormed, link]

end CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeMemNP
