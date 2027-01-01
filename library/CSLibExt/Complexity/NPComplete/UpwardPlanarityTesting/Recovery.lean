/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.SideSigns
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.CornerSigns

/-!
# Recovering the signed link balance

Separate the four corner terms and the four sets of path switches in the boundary sum.
With a common choice of the exterior side, the cell sums have a common weak sign. The
empty collar then forces every one to be zero by cancellation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open SimpleGraph.UpwardFaces Finset Region

variable {d : Grid} {P : Placed d} {q : Fin P.k → Fin P.k → Prop} {x y : ℕ}

namespace Placed

private theorem wall_sum (P : Placed d) (a : x < d.1.length) (b : y < d.1.length)
    (g : Fin P.k → ℤ) :
    (∑ i ∈ P.mids (x, y, false) ∪ P.mids (x + 1, y, true) ∪
      P.mids (x, y + 1, false) ∪ P.mids (x, y, true), g i) =
      (∑ i ∈ P.mids (x, y, false), g i) + (∑ i ∈ P.mids (x + 1, y, true), g i) +
      (∑ i ∈ P.mids (x, y + 1, false), g i) + ∑ i ∈ P.mids (x, y, true), g i := by
  classical
  have dis {e f} (u : Wall x y e) (v : Wall x y f) (ne : e ≠ f) :
      Disjoint (P.mids e) (P.mids f) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact ne (P.mid_owner (u.valid a b) (v.valid a b) (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have bot : Wall x y (x, y, false) := .inl rfl
  have rt : Wall x y (x + 1, y, true) := .inr (.inl rfl)
  have top : Wall x y (x, y + 1, false) := .inr (.inr (.inl rfl))
  have lt : Wall x y (x, y, true) := .inr (.inr (.inr rfl))
  rw [sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dis bot lt (by simp),
    dis rt lt (by simp)⟩, dis top lt (by simp)⟩), sum_union (disjoint_union_left.mpr
    ⟨dis bot top (by simp), dis rt top (by simp)⟩), sum_union (dis bot rt (by simp))]

private theorem decompose (A : Side P.F (P.square x y) q) (a : x < d.1.length)
    (b : y < d.1.length) (g : Fin P.k → ℤ) :
    (∑ t ∈ border P.F q, g t.1) =
      (g (P.pt x y) + g (P.pt (x + 1) y) + g (P.pt (x + 1) (y + 1)) + g (P.pt x (y + 1))) +
      ((∑ i ∈ P.mids (x, y, false), g i) + (∑ i ∈ P.mids (x + 1, y, true), g i) +
      (∑ i ∈ P.mids (x, y + 1, false), g i) + ∑ i ∈ P.mids (x, y, true), g i) := by
  classical
  let W := P.mids (x, y, false) ∪ P.mids (x + 1, y, true) ∪
    P.mids (x, y + 1, false) ∪ P.mids (x, y, true)
  have mem (i) : i ∈ W ↔ ∃ e, Wall x y e ∧ P.Mid e i := by
    simp only [W, mem_union, mids, mem_filter, mem_univ, true_and, Wall, or_and_right,
      exists_or, exists_eq_left]
    grind
  have fresh {i j} (m : Active d (i, j, 0)) : P.pt i j ∉ W := by
    rw [mem]
    rintro ⟨e, h, hm⟩
    exact P.mid_ne (h.valid a b) m hm
  have sw := active_point (d := d) a.le b.le (by omega)
  have se := active_point (d := d) (i := x + 1) a b.le (by omega)
  have ne := active_point (d := d) (i := x + 1) (j := y + 1) a b (by omega)
  have nw := active_point (d := d) (j := y + 1) a.le b (by omega)
  have h₁ := P.points sw se
  have h₂ := P.points sw ne
  have h₃ := P.points sw nw
  have h₄ := P.points se ne
  have h₅ := P.points se nw
  have h₆ := P.points ne nw
  have nodes : (univ.filter fun i => ∃ j, Border P.F q i j) =
      insert (P.pt x y) (insert (P.pt (x + 1) y) (insert (P.pt (x + 1) (y + 1))
        (insert (P.pt x (y + 1)) W))) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, A.side, P.on_square a b, mem_insert, mem]
    grind
  have nw' := fresh nw
  have ne' := fresh ne
  have se' := fresh se
  have sw' := fresh sw
  rw [A.simple.sum_start g, ← wall_sum P a b]
  refine Eq.trans (b := ∑ z ∈ insert (P.pt x y) (insert (P.pt (x + 1) y)
    (insert (P.pt (x + 1) (y + 1)) (insert (P.pt x (y + 1)) W))), g z) ?_ ?_
  · refine sum_congr ?_ fun _ _ => rfl
    rw [← nodes]
    ext; simp
  rw [sum_insert (by simp only [mem_insert]; grind), sum_insert (by simp only [mem_insert]; grind),
    sum_insert (by simp only [mem_insert]; grind), sum_insert nw']
  simp only [add_assoc, W]

open Classical in
private theorem curl_eq (A : Side P.F (P.square x y) q) (h : Core d.1.length x y) :
    (if P.outer q x y then (-2 : ℤ) else 2) + 2 * curl P.signed x y =
      if q P.ext₁ P.ext₂ then -2 else 2 := by
  have a : x < d.1.length := by unfold Core at h; omega
  have b : y < d.1.length := by unfold Core at h; omega
  have bot : (x, y, false) ∈ links d.1.length := Wall.valid (.inl rfl) a b
  have rt : (x + 1, y, true) ∈ links d.1.length := Wall.valid (.inr (.inl rfl)) a b
  have top : (x, y + 1, false) ∈ links d.1.length := Wall.valid (.inr (.inr (.inl rfl))) a b
  have lt : (x, y, true) ∈ links d.1.length := Wall.valid (.inr (.inr (.inr rfl))) a b
  have p := forward_sum A bot (fun _ _ t => .inl (.inl t)) (fun _ => P.aux_off a b bot)
  have r := forward_sum A rt (fun _ _ t => .inl (.inr t)) (fun _ => P.aux_off a b rt)
  have s := reverse_sum A top (fun _ _ t => .inr (.inr t)) (fun _ => P.aux_off a b top)
  have t := reverse_sum A lt (fun _ _ t => .inr (.inl t)) (fun _ => P.aux_off a b lt)
  have eq := (decompose A a b (P.score q)).symm.trans (A.total P.switches.toWeights)
  rw [corners A h] at eq
  unfold score at eq
  rw [p, r, s, t] at eq
  unfold curl
  omega

/-- Any placement of the mesh of a valid grid yields a balanced signing of that grid. -/
theorem balanced (P : Placed d) (h : Valid d) : Balanced d := by
  classical
  obtain ⟨t, ht⟩ := P.uniform
  by_cases pos : t
  · refine balance_of_nonpos h (f := fun e => -P.signed e) (fun e => by simp [P.signed_abs]) ?_
    intro x y m
    obtain ⟨q, A, s⟩ := ht x y m
    have eq := curl_eq A m
    rw [ite_eq_left (s.mpr pos)] at eq
    unfold curl at eq ⊢
    dsimp only
    split at eq <;> omega
  · refine balance_of_nonpos h P.signed_abs ?_
    intro x y m
    obtain ⟨q, A, s⟩ := ht x y m
    have eq := curl_eq A m
    rw [ite_eq_right (mt s.mp pos)] at eq
    split at eq <;> omega

end Placed

/-- An upward drawing of the emitted mesh of a valid grid forces a balanced signing. -/
theorem recover (h : Valid d) (e : UpwardPlanarityTestingFeasible (emit d)) : Balanced d := by
  obtain ⟨P⟩ := placed_of_feasible e
  exact P.balanced h

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
