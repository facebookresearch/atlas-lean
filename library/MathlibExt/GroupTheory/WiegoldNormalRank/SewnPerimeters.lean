/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.List

/-!
# Perimeter circuits after sewing a reversed path

List the darts of a stem from its base to its tip. On the return leg the corresponding darts
occur in reverse order. Swapping the incoming successors at paired darts separates off the rim
and the outside. There is also a two-dart circuit at every internal vertex of the stem; these
are not boundary components of the sewn surface.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D]

private theorem concatenate (x y : D) (u v : List D) :
    ((x :: u) ++ y :: v).formPerm = (x :: u).formPerm *
      swap ((x :: u).getLast (by simp)) y * (y :: v).formPerm := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, List.formPerm_cons_cons, List.getLast_cons_cons, mul_assoc] at *
    rw [← ih a]

/-- The actual perimeter permutation after swapping two incoming successors. The two resulting
lists begin at the attaching darts, so their labels retain their cyclic order. -/
public theorem split_perimeter (x y : D) (u v : List D) (hy : y ∉ x :: u) :
    swap x y * ((x :: u) ++ y :: v).formPerm = (x :: u).formPerm * (y :: v).formPerm := by
  rw [concatenate, Equiv.mul_swap_eq_swap_mul, List.formPerm_apply_getLast,
    List.formPerm_apply_of_notMem hy, ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]

/-- Darts around a polygon based at the beginning of the outward traversal of a cut. -/
@[expose] public def stemPerimeter (ps : List (D × D)) (rim outside : List D) : List D :=
  ps.map Prod.fst ++ rim ++ (ps.map Prod.snd).reverse ++ outside

/-- Resulting perimeter circuits, including circuits at internal stem vertices. -/
@[expose] public def stemCircuits : List (D × D) → List D → List D → List (List D)
  | [], rim, outside => [rim ++ outside]
  | (f, r) :: ps, rim, outside => stemCircuits ps rim [f] ++ [r :: outside]

/-- On dart permutations, sewing in sequence multiplies by the swaps in reverse product order. -/
@[expose] public def sewPerm (ps : List (D × D)) (p : Perm D) : Perm D :=
  ((ps.map fun e ↦ swap e.1 e.2).reverse.prod) * p

/-- A whole stem, with any positive number of edges, yields the displayed circuits by sewing
its opposite traversals. This is an equality of permutations, not just of cell counts. -/
public theorem sew_stem_circuits (ps : List (D × D)) (rim outside : List D)
    (h : (stemPerimeter ps rim outside).Nodup) :
    sewPerm ps (stemPerimeter ps rim outside).formPerm =
      ((stemCircuits ps rim outside).map List.formPerm).prod := by
  induction ps generalizing outside with
  | nil => simp [stemPerimeter, stemCircuits, sewPerm]
  | cons e ps ih =>
    obtain ⟨x, y⟩ := e
    let u := ps.map Prod.fst ++ rim ++ (ps.map Prod.snd).reverse
    have shape : stemPerimeter ((x, y) :: ps) rim outside = (x :: u) ++ y :: outside := by
      simp [stemPerimeter, u, List.append_assoc]
    rw [shape] at h ⊢
    have hh := List.nodup_append.mp h
    have hy : y ∉ x :: u := fun hy ↦ hh.2.2 y hy y List.mem_cons_self rfl
    have hrot : (x :: u).formPerm = (u ++ [x]).formPerm := by
      simpa using ((x :: u).formPerm_rotate_one hh.1).symm
    have hi : (stemPerimeter ps rim [x]).Nodup := by
      simpa [stemPerimeter, u, List.append_assoc] using (List.nodup_rotate (n := 1)).mpr hh.1
    have he := ih [x] hi
    change _ * (stemPerimeter ps rim [x]).formPerm = _ at he
    change _ * (u ++ [x]).formPerm = _ at he
    simp only [sewPerm, List.map_cons, List.reverse_cons, List.prod_append,
      stemCircuits, List.map_append, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, split_perimeter x y u outside hy, hrot, ← mul_assoc, he]

omit [DecidableEq D]

/-- Marked circuits before capping include one circuit per internal stem vertex. -/
public theorem stemCircuits_length (ps : List (D × D)) (rim outside : List D) :
    (stemCircuits ps rim outside).length = ps.length + 1 := by
  induction ps generalizing outside with
  | nil => rfl
  | cons e es ih => cases e; simp [stemCircuits, ih]

/-- Once stem marks are erased, precisely the rim and outside words remain, omitting empty
circuits. This rules out mistakenly counting the extra circuits as relator boundaries. -/
public theorem strip_stem_circuits (keep : D → Bool) (ps : List (D × D)) (rim outside : List D)
    (hn : ps ≠ []) (hd : ∀ e ∈ ps, keep e.1 = false ∧ keep e.2 = false) :
    ((stemCircuits ps rim outside).map (List.filter keep)).filter (fun l ↦ !l.isEmpty) =
      [rim.filter keep, outside.filter keep].filter (fun l ↦ !l.isEmpty) := by
  induction ps generalizing outside with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    obtain ⟨hx, hy⟩ := hd (x, y) List.mem_cons_self
    cases es with
    | nil => simp [stemCircuits, hx, hy]
    | cons b bs =>
      change ((stemCircuits (b :: bs) rim [x] ++ [y :: outside]).map
        (List.filter keep)).filter _ = _
      rw [List.map_append, List.filter_append, ih [x] (List.cons_ne_nil _ _)
        (fun a h ↦ hd a (List.mem_cons_of_mem _ h))]
      have fx : [x].filter keep = [] := by simp [hx]
      have fy : (y :: outside).filter keep = outside.filter keep := by simp [hy]
      simp only [List.map_singleton, fx, fy]
      have dropEmpty (l : List D) : [l, []].filter (fun z ↦ !z.isEmpty) =
          [l].filter (fun z ↦ !z.isEmpty) := by simp [List.filter_cons]
      rw [dropEmpty, ← List.filter_append]
      rfl

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
