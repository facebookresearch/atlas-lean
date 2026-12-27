/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ExtremalWienerIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Entringer–Jackson–Snyder extremal Wiener index theorem: tests

Concrete tests for `SimpleGraph.wienerIndex_starGraph`, `SimpleGraph.wienerIndex_pathGraph`, and
`SimpleGraph.extremal_wienerIndex_of_isTree` on stars, paths, `n = 1`, `n = 4` non-isomorphism,
and the 5-vertex `Y`-tree (`wienerIndex yTree5 Finset.univ = 18`, strictly between `16` and `20`).
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.ExtremalWienerIndex

open _root_.SimpleGraph

example : wienerIndex (starGraph (0 : Fin 1)) Finset.univ = 0 :=
  wienerIndex_starGraph 1 0

example : wienerIndex (starGraph (2 : Fin 5)) Finset.univ = 16 :=
  wienerIndex_starGraph 5 2

example : wienerIndex (pathGraph 4) Finset.univ = 10 ∧
    6 * (4 + 1).choose 3 = (4 - 1) * 4 * (4 + 1) := by
  have h := wienerIndex_pathGraph 4
  exact ⟨by simpa [show (4 + 1).choose 3 = 10 by decide] using h.1, h.2⟩

example : wienerIndex (pathGraph 5) Finset.univ = 20 ∧
    6 * (5 + 1).choose 3 = (5 - 1) * 5 * (5 + 1) := by
  have h := wienerIndex_pathGraph 5
  exact ⟨by simpa [show (5 + 1).choose 3 = 20 by decide] using h.1, h.2⟩

-- Verify the `n = 1` tree extremality bounds and equalities.
example :
    let T : SimpleGraph (Fin 1) := ⊥
    wienerIndex T Finset.univ = 0 ∧
      (∃ c : Fin 1, Nonempty (T ≃g starGraph c)) ∧
      Nonempty (T ≃g pathGraph 1) := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ by fin_cases a; fin_cases b; exact .refl 0⟩, ?_⟩
    rw [← coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    simp
  have h := (extremal_wienerIndex_of_isTree 1 ⊥ hT).2.2.2.2 (by decide)
  exact ⟨h.2.2.1, h.1, h.2.1⟩

-- On `n = 4`, the star and path attain distinct bounds (`9 < 10`) and are non-isomorphic.
example : ¬ Nonempty (starGraph (0 : Fin 4) ≃g pathGraph 4) := by
  intro ⟨e⟩
  have h4 := (extremal_wienerIndex_of_isTree 4 (starGraph (0 : Fin 4))
    (isTree_starGraph 0)).2.2.2.1 (by decide)
  have hw := h4.mpr ⟨e⟩
  rw [wienerIndex_starGraph] at hw
  exact absurd hw (by decide)

-- A 5-vertex tree (`Y`-tree) with exact Wiener index `18`, strictly between `16` and `20`.
private def yTree5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)

private instance instYTree5AdjDecidableRel : DecidableRel yTree5.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)).Adj

private theorem yTree5_isTree : yTree5.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h1 : ∀ x : Fin 5, yTree5.Reachable x 1 := fun x ↦ by
      fin_cases x
      · exact Adj.reachable (by decide)
      · exact .refl 1
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : yTree5.Adj 3 2)).trans (Adj.reachable (by decide))
      · exact Adj.reachable (by decide)
    exact (h1 a).trans (h1 b).symm
  · rw [← yTree5.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

private theorem yTree5_dist_eq_two {u v : Fin 5} (hne : u ≠ v) (h1 : ¬ yTree5.Adj u v)
    {w : Fin 5} (huw : yTree5.Adj u w) (hwv : yTree5.Adj w v) :
    yTree5.dist u v = 2 := by
  have hgt := yTree5_isTree.connected.one_lt_dist_of_ne_of_not_adj hne h1
  have hle : yTree5.dist u v ≤ 2 := dist_le (.cons huw (.cons hwv .nil))
  omega

private theorem yTree5_dist_eq_three {u v : Fin 5} (hne : u ≠ v) (h1 : ¬ yTree5.Adj u v)
    (h2 : ∀ w : Fin 5, ¬ (yTree5.Adj u w ∧ yTree5.Adj w v))
    {a b : Fin 5} (ha : yTree5.Adj u a) (hab : yTree5.Adj a b) (hb : yTree5.Adj b v) :
    yTree5.dist u v = 3 := by
  have hle : yTree5.dist u v ≤ 3 := dist_le (.cons ha (.cons hab (.cons hb .nil)))
  obtain ⟨p, hp⟩ := yTree5_isTree.connected.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact absurd rfl hne
  | cons hxa q =>
    cases q with
    | nil => exact absurd hxa h1
    | cons hyb r =>
      cases r with
      | nil => exact absurd ⟨hxa, hyb⟩ (h2 _)
      | cons _ _ =>
        simp only [Walk.length_cons] at hp
        omega

private theorem yTree5_wienerIndex_eq_sum :
    wienerIndex yTree5 Finset.univ =
      ∑ u : Fin 5, ∑ v : Fin 5, if u < v then yTree5.dist u v else 0 := by
  let iso : yTree5 ≃g yTree5.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  unfold _root_.SimpleGraph.wienerIndex
  have hterm : ∀ u v : {x : Fin 5 // x ∈ (Finset.univ : Finset (Fin 5))},
      (if u.1 < v.1 then
          (yTree5.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).dist
            ⟨u.1, Finset.mem_coe.2 u.2⟩ ⟨v.1, Finset.mem_coe.2 v.2⟩
        else 0) = if u.1 < v.1 then yTree5.dist u.1 v.1 else 0 := by
    intro u v
    split_ifs
    · exact iso.dist_eq u.1 v.1
    · rfl
  simp only [hterm]
  have hin : ∀ u : Fin 5,
      (∑ v ∈ (Finset.univ : Finset (Fin 5)).attach,
          if u < v.1 then yTree5.dist u v.1 else 0) =
        ∑ v : Fin 5, if u < v then yTree5.dist u v else 0 :=
    fun u ↦ Finset.sum_attach _ fun v ↦ if u < v then yTree5.dist u v else 0
  simp_rw [hin]
  exact Finset.sum_attach _ fun u ↦ ∑ v : Fin 5, if u < v then yTree5.dist u v else 0

private theorem yTree5_wienerIndex_eq_18 : wienerIndex yTree5 Finset.univ = 18 := by
  have d01 : yTree5.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have d12 : yTree5.dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have d14 : yTree5.dist 1 4 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have d23 : yTree5.dist 2 3 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have d02 : yTree5.dist 0 2 = 2 :=
    yTree5_dist_eq_two (by decide) (by decide) (w := 1) (by decide) (by decide)
  have d04 : yTree5.dist 0 4 = 2 :=
    yTree5_dist_eq_two (by decide) (by decide) (w := 1) (by decide) (by decide)
  have d13 : yTree5.dist 1 3 = 2 :=
    yTree5_dist_eq_two (by decide) (by decide) (w := 2) (by decide) (by decide)
  have d24 : yTree5.dist 2 4 = 2 :=
    yTree5_dist_eq_two (by decide) (by decide) (w := 1) (by decide) (by decide)
  have d03 : yTree5.dist 0 3 = 3 :=
    yTree5_dist_eq_three (by decide) (by decide) (by decide) (a := 1) (b := 2)
      (by decide) (by decide) (by decide)
  have d34 : yTree5.dist 3 4 = 3 :=
    yTree5_dist_eq_three (by decide) (by decide) (by decide) (a := 2) (b := 1)
      (by decide) (by decide) (by decide)
  rw [yTree5_wienerIndex_eq_sum]
  simp [Fin.sum_univ_five, d01, d02, d03, d04, d12, d13, d14, d23, d24, d34]

example : wienerIndex yTree5 Finset.univ = 18 ∧
    16 < wienerIndex yTree5 Finset.univ ∧ wienerIndex yTree5 Finset.univ < 20 ∧
    ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g starGraph c)) ∧
    ¬ Nonempty (yTree5 ≃g pathGraph 5) := by
  have h := extremal_wienerIndex_of_isTree 5 yTree5 yTree5_isTree
  have hw := yTree5_wienerIndex_eq_18
  have hne_s : ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g starGraph c)) := by
    rintro ⟨c, ⟨e⟩⟩
    have h4 : (starGraph c).degree c = 4 := by
      rw [degree_starGraph_center, Fintype.card_fin]
    rw [← e.symm.degree_eq] at h4
    have hle : ∀ j : Fin 5, yTree5.degree j ≤ 3 := fun j ↦ by
      fin_cases j <;> decide
    exact absurd h4 (by have := hle (e.symm c); omega)
  have hne_p : ¬ Nonempty (yTree5 ≃g pathGraph 5) := by
    rintro ⟨e⟩
    have hc : (pathGraph 5).degree (e 1) = 3 := by
      rw [e.degree_eq]
      decide
    have hle : ∀ j : Fin 5, (pathGraph 5).degree j ≤ 2 := by
      intro j
      fin_cases j <;> decide
    exact absurd hc (by have := hle (e 1); omega)
  have hlb := (h.2.2.1 (by decide)).not.mpr hne_s
  have hub := (h.2.2.2.1 (by decide)).not.mpr hne_p
  have h6 : (5 + 1).choose 3 = 20 := by decide
  exact ⟨hw, by omega, by omega, hne_s, hne_p⟩

end MathlibExtTest.Combinatorics.SimpleGraph.ExtremalWienerIndex
