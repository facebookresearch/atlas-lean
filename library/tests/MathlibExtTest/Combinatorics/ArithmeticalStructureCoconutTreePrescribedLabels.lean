/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTree

/-! Regression checks for smooth coconut structures with prescribed labels. -/

open MetaMathlibExt

private theorem adj_leaf_path {p s : ℕ} (j : Fin s) (i : Fin p) :
    (coconutTree p s).Adj (.inr j) (.inl i) ↔ i.val + 1 = p := by
  rw [SimpleGraph.adj_comm, coconutTree_adj_inl_inr]

-- The path labels are (1, 2, 3) and the single leaf has label 1. The neighbor sums
-- are 2, 4, 3 along the path and 3 at the leaf, giving d-labels (2, 2, 1 | 3).
example :
    IsSmoothCoconut 3 1 (Sum.elim ![2, 2, 1] ![3]) (Sum.elim ![1, 2, 3] ![1]) := by
  let d : Fin 3 ⊕ Fin 1 → ℕ := Sum.elim ![2, 2, 1] ![3]
  let r : Fin 3 ⊕ Fin 1 → ℕ := Sum.elim ![1, 2, 3] ![1]
  have h : IsArithmeticalStructure (coconutTree 3 1) d r := by
    apply isArithmeticalStructure_iff_fintype.mpr
    refine ⟨by decide, by decide, ?_, fun g hg => Nat.dvd_one.mp (hg (.inr 0))⟩
    intro v
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]
    rcases v with i | j
    · fin_cases i <;> simp [coconutTree_adj_inl_inl, coconutTree_adj_inl_inr, d, r]
    · fin_cases j
      simp [adj_leaf_path, d, r]
  exact (h.isSmoothCoconut_iff (by decide)).mpr
    ⟨by decide, Fin.strictMono_iff_lt_succ.mpr (by decide)⟩

-- When the leaf sum already equals the central label, the path needs only the centre.
example : IsSmoothCoconut 1 2 (Sum.elim ![1] ![2, 2]) (Sum.elim ![2] ![1, 1]) := by
  let d : Fin 1 ⊕ Fin 2 → ℕ := Sum.elim ![1] ![2, 2]
  let r : Fin 1 ⊕ Fin 2 → ℕ := Sum.elim ![2] ![1, 1]
  have h : IsArithmeticalStructure (coconutTree 1 2) d r := by
    apply isArithmeticalStructure_iff_fintype.mpr
    refine ⟨by decide, by decide, ?_, fun g hg => Nat.dvd_one.mp (hg (.inr 0))⟩
    intro v
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
    rcases v with i | j
    · fin_cases i
      simp [coconutTree_adj_inl_inr, d, r]
    · fin_cases j <;>
        simp [adj_leaf_path, coconutTree_not_adj_inr_inr, d, r]
  exact (h.isSmoothCoconut_iff (by decide)).mpr
    ⟨by decide, Fin.strictMono_iff_lt_succ.mpr (by decide)⟩

-- Client use: there is exactly one path length with centre 3 and a single leaf labeled 1.
example : ∃! p : ℕ, ∃ hp : 0 < p, ∃ d r : Fin p ⊕ Fin 1 → ℕ, IsSmoothCoconut p 1 d r ∧
    (∀ i, r (.inr i) = 1) ∧ r (.inl ⟨p - 1, by omega⟩) = 3 :=
  (existsUnique_isSmoothCoconut (s := 1) (c := 3) le_rfl (fun _ => 1)
    (fun _ => by decide) (fun _ => one_dvd _) (fun _ => by decide)
    (fun _ _ h => Nat.dvd_one.mp (h 0))).1
