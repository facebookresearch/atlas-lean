/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tours through touching diamonds

For at least two points, attach a natural radius to each. When the distance between distinct
indices is at least the sum of their radii, twice the sum of the radii bounds the
tour length from below. Equality forces every step to be a contact. We retain the
condition that the successor has a single orbit on the whole index type.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm
open GeometricTravelingSalesman (point)

variable (P : List ((ℕ × ℕ) × ℕ × ℕ)) (B : ℕ)

private theorem tourLength_eq_sum (u : List (Fin P.length)) (hu : u.Nodup) (hall : ∀ i, i ∈ u) :
    Tsp.TourLength (toTspInstance (P, B)).2.1 (u.map Fin.val) =
      ∑ i, rectilinearDist (point (P.get i)) (point (P.get (u.formPerm i))) := by
  have he : u.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (hall i)
  rw [← he, List.sum_toFinset _ hu]
  simp only [Tsp.TourLength, toTspInstance, List.length_map]
  congr 1
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  have h : i < u.length := by simpa using hi'
  have hk : (i + 1) % u.length < u.length := Nat.mod_lt _ (by omega)
  simp only [List.getElem_map, List.getElem_range, List.formPerm_apply_getElem _ hu,
    List.getD_eq_getElem _ _ (show i < (u.map Fin.val).length by simpa),
    List.getD_eq_getElem _ _ (show (i + 1) % u.length < (u.map Fin.val).length by simpa)]
  simp [List.getD_eq_getElem?_getD]

/-- For a list of at least two encoded points and any natural budget, feasibility is
equivalent to a permutation with a single orbit on all indices whose sum of Manhattan
distances to successors is at most the budget. -/
public theorem feasible_iff_cycle (hn : 2 ≤ P.length) :
    RectilinearTravelingSalesmanFeasible (P, B) ↔
      ∃ s : Perm (Fin P.length), s.IsCycleOn Set.univ ∧
        ∑ i, rectilinearDist (point (P.get i)) (point (P.get (s i))) ≤ B := by
  constructor
  · rintro ⟨t, ht, hl, hc, hb⟩
    change t.length = P.length at hl
    have hp := ((List.nodup_range (n := P.length)).subperm
      (l₂ := t) (fun j hj => hc j (List.mem_range.mp hj))).perm_of_length_le
        (by rw [List.length_range, hl])
    have hlt : ∀ j ∈ t, j < P.length := fun _ hj => List.mem_range.mp (hp.mem_iff.mpr hj)
    let u := t.pmap (fun j h => (⟨j, h⟩ : Fin P.length)) hlt
    have he : u.map Fin.val = t := by
      dsimp [u]
      rw [List.map_pmap]
      exact (List.pmap_eq_map (f := id) hlt).trans (List.map_id _)
    have hu : u.Nodup := List.Nodup.of_map Fin.val (he.symm ▸ ht)
    have hall (i : Fin P.length) : i ∈ u := by
      have hi : i.val ∈ u.map Fin.val := he.symm ▸ hc i i.isLt
      obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
      exact Fin.ext hji ▸ hj
    refine ⟨u.formPerm, ?_, ?_⟩
    · simpa [Set.eq_univ_of_forall (s := {i | i ∈ u}) hall] using hu.isCycleOn_formPerm
    · rw [← tourLength_eq_sum P B u hu hall, he]
      exact hb
  · rintro ⟨s, hs, hb⟩
    let x : Fin P.length := ⟨0, by omega⟩
    have hx := hs.apply_ne (Set.nontrivial_univ_iff.mpr (Fin.nontrivial_iff_two_le.mpr hn))
      (Set.mem_univ x)
    have hxy (y : Fin P.length) : s.SameCycle x y := hs.2 (Set.mem_univ x) (Set.mem_univ y)
    have hall (i : Fin P.length) : i ∈ s.toList x :=
      mem_toList_iff.mpr ⟨hxy i, mem_support.mpr hx⟩
    have hu := nodup_toList s x
    have he : (s.toList x).formPerm = s := by
      ext i
      rw [formPerm_toList, cycleOf_apply, ite_eq_left (hxy i)]
    refine ⟨(s.toList x).map Fin.val, hu.map Fin.val_injective, ?_, ?_, ?_⟩
    · have ha : (s.toList x).toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
        List.mem_toFinset.mpr (hall i)
      change ((s.toList x).map Fin.val).length = P.length
      rw [List.length_map, ← List.toFinset_card_of_nodup hu, ha, Finset.card_univ, Fintype.card_fin]
    · exact fun i hi => List.mem_map.mpr ⟨⟨i, hi⟩, hall _, rfl⟩
    · rw [tourLength_eq_sum P B _ hu hall, he]
      exact hb

/-- Suppose there are at least two encoded points and the Manhattan distance between
points at different indices is at least the sum of their natural radii. At budget twice
the sum of the radii, feasibility is equivalent to a single cycle on all indices in which
every distance to a successor equals the sum of the two radii. -/
public theorem feasible_iff_tight_cycle (hn : 2 ≤ P.length) (r : Fin P.length → ℕ)
    (hsep : ∀ i j, i ≠ j → r i + r j ≤ rectilinearDist (point (P.get i)) (point (P.get j))) :
    RectilinearTravelingSalesmanFeasible (P, 2 * ∑ i, r i) ↔
      ∃ s : Perm (Fin P.length), s.IsCycleOn Set.univ ∧
        ∀ i, rectilinearDist (point (P.get i)) (point (P.get (s i))) = r i + r (s i) := by
  rw [feasible_iff_cycle P _ hn]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have hsum : ∑ i, (r i + r (s i)) = 2 * ∑ i, r i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp s r, two_mul]
  have hle (i : Fin P.length) (_ : i ∈ Finset.univ) := hsep i (s i)
    (hs.apply_ne (Set.nontrivial_univ_iff.mpr (Fin.nontrivial_iff_two_le.mpr hn))
      (Set.mem_univ i)).symm
  rw [← hsum]
  constructor
  · intro h
    exact fun i => ((Finset.sum_eq_sum_iff_of_le hle).mp
      (le_antisymm (Finset.sum_le_sum hle) h) i (Finset.mem_univ _)).symm
  · intro h
    exact (Finset.sum_congr rfl fun i _ => h i).le

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
