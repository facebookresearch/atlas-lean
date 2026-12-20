/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.CutEquivalentTrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset SimpleGraph Cslib.Algorithms.Lean.Graph
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsSTCut isSTCut_iff cutCapacity)
open scoped NNReal

namespace CutEquivalentTreesTest

private abbrev V := Fin 3
private abbrev T := pathGraph 3
private abbrev triangle (_ : Sym2 V) : ℝ≥0 := 1
private abbrev cost (w : Sym2 V → ℝ≥0) := cutCapacity (fun x y ↦ (w s(x, y) : ℝ))

-- Every proper cut of the unit triangle has capacity two.
private theorem triangle_cost {s t : V} {X : Finset V} (h : IsSTCut s t X) :
    cost triangle X = 2 := by
  have hs : s ∈ X := (isSTCut_iff.mp h).1
  have h₁ := card_pos.mpr ⟨_, hs⟩
  have h₂ := card_lt_univ_of_notMem (isSTCut_iff.mp h).2
  rw [Fintype.card_fin] at h₂
  have hh : X.card = 1 ∨ X.card = 2 := by omega
  rcases hh with hh | hh <;> simp [cost, cutCapacity, card_sdiff_of_subset (subset_univ X), hh]

private theorem adjacent_shore {u v : V} (h : T.Adj u v) :
    IsSTCut u v (fundamentalShore T s(u, v) u) := by
  classical
  have hb := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph 3) h)
  apply isSTCut_iff.mpr
  simpa [fundamentalShore] using hb

private theorem triangle_tree : IsCutEquivalentTree triangle T (fun _ ↦ 2) := by
  apply (cutEquivalentTree_iff_fundamental_cuts triangle T _ (isTree_pathGraph_add_one 2)
    (by intros; norm_num)).mpr
  intro u v huv
  have h := adjacent_shore huv
  exact ⟨isMinimumSTCut_iff.mpr ⟨h, fun Y hy ↦ (triangle_cost h).le.trans (triangle_cost hy).ge⟩,
    triangle_cost h⟩

-- The 0--2 query has two equally light edges. Both shores, not just one tie choice, are optimal.
example : ∀ e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 V)),
    IsMinimumSTCut (cost triangle) 0 2 (fundamentalShore T e 0) := by
  let p : T.Path 0 2 := ⟨.cons (by decide : T.Adj 0 1) (.cons (by decide : T.Adj 1 2) .nil),
    by simp [Walk.cons_isPath_iff]⟩
  intro e he
  exact (triangle_tree.2 0 2 (by decide) p e (by simpa [p] using he) (by simp)).1

-- A different unit graph on the same vertices, with edges 0--1 and 0--2. All pairwise
-- minimum cut values are one; the singleton {0}, however, has capacity two.
private def starN (e : Sym2 V) : ℕ := if 0 ∈ e then 1 else 0
private abbrev star (e : Sym2 V) : ℝ≥0 := starN e
private def natCut (X : Finset V) := ∑ u ∈ X, ∑ v ∈ univ \ X, starN s(u, v)

private theorem star_cost (X : Finset V) : cost star X = (natCut X : ℝ) := by
  simp [cost, cutCapacity, natCut, star]

private theorem star_value (s t : V) (hst : s ≠ t) : minSTCutValue (cost star) s t hst = 1 := by
  have checks : ∀ x y : V, x ≠ y → ∃ X : Finset V, x ∈ X ∧ y ∉ X ∧ natCut X = 1 ∧
      ∀ Y : Finset V, x ∈ Y → y ∉ Y → 1 ≤ natCut Y := by decide
  obtain ⟨X, hs, ht, hX, hlow⟩ := checks s t hst
  have hmin : IsMinimumSTCut (cost star) s t X := isMinimumSTCut_iff.mpr ⟨isSTCut_iff.mpr ⟨hs, ht⟩,
    fun Y hy ↦ by
      rw [star_cost, star_cost, hX]
      exact_mod_cast hlow Y (isSTCut_iff.mp hy).1 (isSTCut_iff.mp hy).2⟩
  rw [minSTCutValue_eq hst hmin, star_cost, hX]; norm_num

private theorem end_shore : fundamentalShore T s(0, 1) 0 = {0} := by
  classical
  let D := T.deleteEdges {s(0, 1)}
  have noStep : ∀ v : V, ¬D.Adj 0 v := by
    intro v; rw [deleteEdges_adj]; fin_cases v <;> decide
  ext v
  suffices D.Reachable 0 v ↔ v = 0 by simpa [fundamentalShore, D] using this
  constructor
  · intro h
    obtain h := (reachable_iff_reflTransGen _ _).mp h
    induction h with
    | refl => rfl
    | tail prev step ih =>
      have eq := ih ((reachable_iff_reflTransGen _ _).mpr prev)
      exact (noStep _ (eq ▸ step)).elim
  · rintro rfl; exact .refl _

example : IsFlowEquivalentTree star T (fun _ ↦ 1) ∧ ¬IsCutEquivalentTree star T (fun _ ↦ 1) := by
  refine ⟨⟨isTree_pathGraph_add_one 2, fun _ _ ↦ zero_lt_one,
    fun s t hst _ _ _ _ ↦ star_value s t hst⟩, ?_⟩
  intro h
  have cert := (cutEquivalentTree_iff_fundamental_cuts star T _ (isTree_pathGraph_add_one 2)
    (fun _ _ ↦ zero_lt_one)).mp h 0 1 (by decide)
  have eq : cost star (fundamentalShore T s(0, 1) 0) = 1 := cert.2
  rw [end_shore, star_cost, show natCut {0} = 2 by decide] at eq
  norm_num at eq

-- The local approximate criterion suffices even for nonadjacent queries with tied minima.
example : IsApproxCutEquivalentTree triangle T (fun _ ↦ 2) (1 / 2) := by
  apply (approxCutEquivalentTree_iff_fundamental_cuts triangle T _ (isTree_pathGraph_add_one 2)
    (by intros; norm_num) _ (by norm_num)).mpr
  intro u v huv
  have loc := (cutEquivalentTree_iff_fundamental_cuts triangle T _ (isTree_pathGraph_add_one 2)
    (by intros; norm_num)).mp triangle_tree u v huv
  refine ⟨loc.2, ?_⟩
  rw [minSTCutValue_eq huv.ne loc.1, loc.2]
  norm_num

-- Even with slack, an edge cannot report an arbitrary number when its shore has the right cost.
example : ¬IsApproxCutEquivalentTree triangle T (fun _ ↦ 1) 1 := by
  intro h
  have cert := (approxCutEquivalentTree_iff_fundamental_cuts triangle T _
    (isTree_pathGraph_add_one 2) (fun _ _ ↦ zero_lt_one) 1 zero_lt_one).mp h 0 1 (by decide)
  have eq : cost triangle (fundamentalShore T s(0, 1) 0) = 1 := cert.1
  rw [triangle_cost (adjacent_shore (by decide : T.Adj 0 1))] at eq
  norm_num at eq

end CutEquivalentTreesTest
