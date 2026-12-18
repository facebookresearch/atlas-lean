/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset

-- The strict average-degree inequality alone would not exclude K₅ (average degree four).
-- The constant term in the sharp degree-sum bound does exclude it.
example : ¬(⊤ : SimpleGraph (Fin 5)).IsPlanar := by
  intro hp
  have h := (hp.degree_sum_bounds _ (by decide)).1
  rw [sum_degrees_eq_twice_card_edges, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  norm_num [Nat.choose] at h

-- The smallest permitted order already attains the sharp degree-sum bound, in a genuine drawing.
private def point : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

private lemma planar_triangle : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  have hinj : Function.Injective point := by
    intro i j he
    fin_cases i <;> fin_cases j <;> norm_num [point, Prod.mk.injEq] at *
  refine Or.inr ⟨point, hinj, fun {_ _} h => hinj.ne h, ?_⟩
  intro a b c d hab hcd hdiff p hp
  obtain ⟨⟨s, hs, hs', hx, hy⟩, ⟨t, ht, ht', hx', hy'⟩⟩ := hp
  change a ≠ b at hab
  change c ≠ d at hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [point, Set.pair_comm, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.ext_iff] at * <;> grind

example : (∑ v, (⊤ : SimpleGraph (Fin 3)).degree v) = 6 * Fintype.card (Fin 3) - 12 ∧
    ∃ v, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 5 := by
  refine ⟨?_, (planar_triangle.degree_sum_bounds _ (by decide)).2.2⟩
  rw [sum_degrees_eq_twice_card_edges, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide
