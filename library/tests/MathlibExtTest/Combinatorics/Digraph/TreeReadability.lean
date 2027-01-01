/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.TreeReadability
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The four-vertex path: a tight, non-strict `P₄` weighting -/

namespace MathlibExtTest.TreeReadability
open MathlibExt.Combinatorics.Digraph.OverlapReadability

private def R (s p : Bool) : Prop := s = true ∨ p = false
private def weight (s p : Bool) : ℕ := if s && !p then 2 else 1

private def numbering : Bool ⊕ Bool ≃ Fin 4 where
  toFun
    | .inl false => 0
    | .inr false => 1
    | .inl true => 2
    | .inr true => 3
  invFun i := if i = 0 then .inl false else if i = 1 then .inr false
    else if i = 2 then .inl true else .inr true
  left_inv := by decide
  right_inv := by decide

private theorem tree : (bipGraph R).IsTree := by
  let iso : bipGraph R ≃g SimpleGraph.pathGraph 4 :=
    { toEquiv := numbering
      map_rel_iff' := by
        intro x y; rw [SimpleGraph.pathGraph_adj, bipGraph, SimpleGraph.fromRel_adj]
        cases x with | inl x | inr x =>
          cases y with | inl y | inr y => cases x <;> cases y <;> simp [numbering, bipAdj, R] }
  exact iso.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one 3)

private theorem decomp : IsDecomposition R weight 2 := by unfold IsDecomposition R weight; decide
private theorem weakRule : SatisfiesP4Rule R weight := by unfold SatisfiesP4Rule R weight; decide

-- The weights are 1, 2, 1. The middle weight equals the sum, not strictly more.
example : ¬ SatisfiesStrictP4Rule R weight := by unfold SatisfiesStrictP4Rule R weight; decide

example : bipReadability R = 2 := by
  have bound : p4Number R ≤ 2 := Nat.sInf_le ⟨weight, decomp, weakRule⟩
  apply Nat.le_antisymm ((bipReadability_le_p4Number_of_isTree R tree).trans bound)
  apply le_trans _ (p4Number_le_bipReadability R)
  by_contra! small
  have poss : Set.Nonempty {k | ∃ w, IsDecomposition R w k ∧ SatisfiesP4Rule R w} :=
    ⟨2, weight, decomp, weakRule⟩
  obtain ⟨w, hd, hr⟩ := Nat.sInf_mem poss
  have unit (s p : Bool) (e : R s p) : w s p = 1 := by
    have h := hd s p e; change 0 < w s p ∧ w s p ≤ p4Number R at h; omega
  have mid := hr true false true false (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    (by decide : ¬ (false = true ∨ true = false))
  rw [unit true true (.inl rfl), unit false false (.inr rfl), unit true false (.inl rfl)] at mid
  exact (by decide : ¬ (1 + 1 ≤ (1 : ℕ))) (mid (by decide))

end MathlibExtTest.TreeReadability
