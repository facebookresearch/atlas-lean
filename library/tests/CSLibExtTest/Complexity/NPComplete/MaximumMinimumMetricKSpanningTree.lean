/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.NormNum

/-! # Tests for `satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree`

A concrete two-vertex metric instance is well formed and feasible, and the reduction maps a
satisfiable formula, an unsatisfiable formula, the empty formula and an undecodable bit string
to the matching answers.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

example : WellFormed (2, [[0, 2], [2, 0]], 2, 2) := by
  norm_num [WellFormed, dist, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one]

example : MaximumMinimumMetricKSpanningTreeFeasible (2, [[0, 2], [2, 0]], 2, 2) := by
  classical
  refine ⟨Finset.univ, by simp, ?_⟩
  intro T hT
  have hc : T.edgeFinset.card = 1 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] at h
    omega
  have he : ∀ e ∈ T.edgeFinset, edgeLength (2, [[0, 2], [2, 0]], 2, 2) Finset.univ e = 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hadj : T.Adj a b := by simpa using he
      have hne : a.val ≠ b.val := fun h => hadj.ne (Subtype.ext h)
      change min (dist (2, [[0, 2], [2, 0]], 2, 2) a.val b.val)
        (dist (2, [[0, 2], [2, 0]], 2, 2) b.val a.val) = 2
      have hab : (a.val.val = 0 ∧ b.val.val = 1) ∨
          (a.val.val = 1 ∧ b.val.val = 0) := by
        have ha := a.val.isLt
        have hb := b.val.isLt
        have hn := Fin.val_ne_of_ne hne
        omega
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [dist, ha, hb]
  apply le_of_eq
  calc
    2 = ∑ _e ∈ T.edgeFinset, (2 : ℕ) := by simp [hc]
    _ = _ := Finset.sum_congr rfl fun e h => (he e h).symm

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumMinimumMetricKSpanningTreeDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    maximumMinimumMetricKSpanningTreeDec
      (f (Cslib.CookLevin.encodeCNF [[]])) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← hf, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun x => decide (x = 0), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, by simp⟩
    · exact ⟨1, false, by simp, by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, _⟩ := hv [] (by simp)
    simp at hx

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumMinimumMetricKSpanningTreeDec (f (Cslib.CookLevin.encodeCNF [])) = true ∧
    maximumMinimumMetricKSpanningTreeDec (f []) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← hf, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
