/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CurrentFluctuationSymmetry

/-!
# Tests of the current fluctuation symmetry

The triangle uses the tree `0 → 1 → 2` and chord `2 → 0`. Its asymmetric rates on both a tree
edge and the chord distinguish the full cycle affinity from the chord's log rate ratio alone.
-/

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationSymmetry

open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
open Filter Topology

private noncomputable def triangle : SchnakenbergNetwork (Fin 3) Unit where
  W x y := if x = y then 0 else if (x, y) = (0, 1) then 2 else if (x, y) = (2, 0) then 3 else 1
  T := SimpleGraph.pathGraph 3
  chord _ := (2, 0)

private lemma triangle_valid : triangle.Valid where
  nonneg x y := by dsimp [triangle]; split_ifs <;> norm_num
  pos_iff x y h := by
    simp only [triangle, ite_eq_right h, ite_eq_right (Ne.symm h)]
    split_ifs <;> norm_num
  isTree := SimpleGraph.isTree_pathGraph_add_one 2
  tree_pos x y h := by
    simp only [triangle, ite_eq_right h.ne]
    split_ifs <;> norm_num
  chord_pos _ := by norm_num [triangle]; decide
  chord_unique x y h _ ht := by
    have geom : ∀ a b : Fin 3, a ≠ b → ¬(SimpleGraph.pathGraph 3).Adj a b →
        ∃! p : Unit × Bool, ((2, 0) : Fin 3 × Fin 3) = (if p.2 then (a, b) else (b, a)) := by
      unfold ExistsUnique
      decide
    exact geom x y h ht

private lemma triangle_affinity (l : Unit) :
    triangle.affinity triangle_valid.isTree l = Real.log 6 := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  let w : triangle.T.Walk 0 2 := .cons h01 (.cons h12 .nil)
  have hw : w.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    decide +revert
  have he : triangle.treePath triangle_valid.isTree 0 2 = w :=
    (triangle_valid.isTree.existsUnique_path 0 2).unique
      (triangle_valid.isTree.existsUnique_path 0 2).choose_spec.1 hw
  change Real.log (triangle.W 2 0 / triangle.W 0 2) +
    ((triangle.treePath triangle_valid.isTree 0 2).darts.map _).sum = _
  rw [he]
  change Real.log (triangle.W 2 0 / triangle.W 0 2) + (Real.log (triangle.W 0 1 / triangle.W 1 0) +
    (Real.log (triangle.W 1 2 / triangle.W 2 1) + 0)) = Real.log 6
  norm_num [triangle, ← Real.log_mul]

example (s : ℝ) (ω₀ : Fin 3) :
    triangle.Q ω₀ (fun _ => s) = triangle.Q ω₀ (fun _ => Real.log 6 - s) := by
  simpa only [triangle_affinity] using (Q_symm triangle triangle_valid (fun _ => s)).2 ω₀

example (s : ℝ) : triangle.Q 0 (fun _ => s) = triangle.Q 2 (fun _ => s) := by
  obtain ⟨q, hq⟩ := (Q_symm triangle triangle_valid (fun _ => s)).1
  exact (hq 0).limUnder_eq.trans (hq 2).limUnder_eq.symm

end DomainsTest.Biology.Biophysics.CurrentFluctuationSymmetry
