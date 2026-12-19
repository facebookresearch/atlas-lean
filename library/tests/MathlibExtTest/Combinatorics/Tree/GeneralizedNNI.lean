/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tree.GeneralizedNNI
public import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Checks for generalized nearest-neighbor interchanges -/

public section

open SimpleGraph SimpleGraph.NodeLabeledTree

namespace GeneralizedNNITest

private abbrev star {L : Type*} (r : L) : Tree L := ⟨starGraph r, isTree_starGraph r⟩

-- A one-vertex tree lies on the diagonal: the strict upper bound must not apply here.
example : gnniDist (star ()) (star ()) = 0 ∧ rfDist (star ()) (star ()) = 0 :=
  ⟨edist_self, by simp [rfDist]⟩

-- The stars have identical unlabeled shape, but the labels of their centers differ.
-- Two branches move together across the pendant edge 0–1; nothing moves back.
public theorem gnniDist_distinct_centers :
    gnniDist ⟨starGraph (0 : Fin 4), isTree_starGraph 0⟩ ⟨starGraph 1, isTree_starGraph 1⟩ = 1 := by
  apply edist_eq_one_iff_adj.mpr
  refine ⟨?_, 0, 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have e : (star (0 : Fin 4)).val.Adj 0 2 := by decide
    rw [show star 0 = star (1 : Fin 4) from h] at e
    exact (by decide : ¬(starGraph (1 : Fin 4)).Adj 0 2) e
  all_goals decide

-- Swapping the two ends of the pivot 1–2 changes both branches of the four-vertex path.
-- The graph is isomorphic as an unlabeled path, but it is one interchange away, not zero.
private abbrev path : Tree (Fin 4) := ⟨pathGraph 4, isTree_pathGraph_add_one 3⟩

private abbrev swapped : Tree (Fin 4) :=
  ⟨(pathGraph 4).comap (Equiv.swap 1 2),
    (Iso.comap (Equiv.swap 1 2) (pathGraph 4)).isTree_iff.mpr path.property⟩

example : gnniDist path swapped = 1 := by
  apply edist_eq_one_iff_adj.mpr
  refine ⟨?_, 1, 2, ?_, ?_, ?_, ?_⟩
  · intro h
    have e : path.val.Adj 0 1 := by decide
    rw [h] at e
    exact (by decide : ¬swapped.val.Adj 0 1) e
  all_goals decide

-- The only possible common pivot is 0–1. A move there cannot remove the outside edge 2–3.
example : gnniDist path (star 0) ≠ 1 := by
  intro h
  obtain ⟨_, a, b, hmove⟩ := edist_eq_one_iff_adj.mp h
  have noPivot : ∀ a b : Fin 4, path.val.Adj a b → (star 0).val.Adj a b →
      ¬ (∀ x : Fin 4, x ≠ a → x ≠ b → ∀ y : Fin 4, y ≠ a → y ≠ b →
        (path.val.Adj x y ↔ (star 0).val.Adj x y)) := by decide
  exact noPivot a b hmove.pivot hmove.pivot' hmove.outside

-- The pivot and the outside edges alone do not suffice: for pivot 0–1, sliding the
-- attachment from vertex 2 to vertex 3 is not an interchange of the branches at 0 and 1.
example : ¬ InterchangesAt (pathGraph 4) ((pathGraph 4).comap (Equiv.swap 2 3)) 0 1 := by
  intro h
  exact (by decide : ¬ _ ) (h.branches 2 (by decide) (by decide))

-- In a star the split of the edge to a leaf isolates precisely that label.
private theorem star_edgeSplit {c i : Fin 3} (h : i ≠ c) :
    edgeSplit (star c) s(i, c) = s(({i} : Finset (Fin 3)), {i}ᶜ) := by
  classical
  let G := starGraph c
  have adj (x : Fin 3) (hx : x ≠ c) : G.Adj x c := (starGraph_center_adj' hx.symm)
  have side (x : Fin 3) : G.dist x i < G.dist x c ↔ x = i := by
    constructor
    · intro hlt
      by_cases hx : x = c
      · subst x
        simp at hlt
      · rw [dist_eq_one_iff_adj.mpr (adj x hx)] at hlt
        exact (connected_starGraph c).dist_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)
    · intro hx
      subst x
      rw [dist_self, dist_eq_one_iff_adj.mpr (adj i h)]
      decide
  unfold edgeSplit
  rw [Sym2.lift_mk]
  apply congrArg₂ (fun (A B : Finset (Fin 3)) => s(A, B))
  · ext x
    simpa using side x
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_singleton]
    change G.dist x c < G.dist x i ↔ x ≠ i
    refine Iff.trans ?_ (side x).not
    exact ⟨fun hlt => not_lt_of_gt hlt, fun hn =>
      lt_of_le_of_ne (le_of_not_gt hn) ((isTree_starGraph c).dist_ne_of_adj x (adj i h)).symm⟩

private abbrev leafSplit (i : Fin 3) := s(({i} : Finset (Fin 3)), {i}ᶜ)

-- A three-vertex star has exactly two splits. Changing the center replaces one split and
-- keeps the other, giving RF = 2 (not 1 for a shared split, nor 4 from double orientation).
private theorem star_splits {c i j : Fin 3} (hi : i ≠ c) (hj : j ≠ c)
    (edges : ∀ u v : Fin 3, (starGraph c).Adj u v ↔
      s(u,v) = s(i,c) ∨ s(u,v) = s(j,c)) :
    splits (star c) = {leafSplit i, leafSplit j} := by
  classical
  ext p
  rw [mem_splits_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases (edges u v).mp he with h | h
      · exact Or.inl (h ▸ star_edgeSplit hi)
      · exact Or.inr (h ▸ star_edgeSplit hj)
  · rintro (rfl | rfl)
    · exact ⟨s(i,c), starGraph_center_adj' hi.symm, star_edgeSplit hi⟩
    · exact ⟨s(j,c), starGraph_center_adj' hj.symm, star_edgeSplit hj⟩

open scoped symmDiff in
example : rfDist (star (0 : Fin 3)) (star 1) = 2 := by
  have S := star_splits (c := 0) (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have T := star_splits (c := 1) (i := 0) (j := 2) (by decide) (by decide) (by decide)
  unfold rfDist
  rw [S, T]
  have h10 : leafSplit 1 ≠ leafSplit 0 := by decide
  have h12 : leafSplit 1 ≠ leafSplit 2 := by decide
  have h02 : leafSplit 0 ≠ leafSplit 2 := by decide
  have hd : {leafSplit 1, leafSplit 2} ∆ {leafSplit 0, leafSplit 2} =
      ({leafSplit 1, leafSplit 0} : Finset _) := by
    ext p
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  exact (congrArg Finset.card (by
    convert hd using 1
    ext p
    simp [Finset.mem_symmDiff]) : _ = ({leafSplit 1, leafSplit 0} : Finset _).card).trans
      (by decide)

end GeneralizedNNITest
