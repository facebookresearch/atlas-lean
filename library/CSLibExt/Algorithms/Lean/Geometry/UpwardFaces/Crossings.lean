/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Straight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A crossing bound from the signs of faces

Count crossings of the horizontal ray starting at a test point. Use the lower endpoint
but not the upper endpoint of an edge. At a tie strictly inside an edge count only the
downward dart. Thus opposite darts cancel except at the edges whose relative interiors
contain the test point. A positive face has nonnegative count, and the outside face can
pay for at most one such edge.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Cslib.Algorithms.Lean.Geometry Finset

variable {A B C Z : ℝ × ℝ}

private noncomputable def ray (Z A B : ℝ × ℝ) : ℤ :=
  if A.2 ≤ Z.2 ∧ Z.2 < B.2 ∧ 0 < planarTurn A B Z then 1
  else if B.2 ≤ Z.2 ∧ Z.2 < A.2 ∧
    (planarTurn A B Z < 0 ∨ (B.2 < Z.2 ∧ planarTurn A B Z = 0)) then -1 else 0

private theorem ray_turn (h : 0 < planarTurn A B C) (w : ray Z A B = -1) :
    ray Z B C = 1 ∨ ray Z C A = 1 := by
  have hw : B.2 ≤ Z.2 ∧ Z.2 < A.2 ∧
      (planarTurn A B Z < 0 ∨ (B.2 < Z.2 ∧ planarTurn A B Z = 0)) := by
    unfold ray at w; grind
  obtain ⟨bz, za, q⟩ := hw
  have ab := sub_pos.mpr (bz.trans_lt za)
  by_cases c : Z.2 < C.2
  · have t : (Z.2 - B.2) * planarTurn A B C = (A.2 - B.2) * planarTurn B C Z +
        (C.2 - B.2) * planarTurn A B Z := by simp only [turn_eq]; ring
    have u : 0 < planarTurn B C Z := by
      by_contra! n
      have g := mul_nonpos_of_nonneg_of_nonpos ab.le n
      rcases q with lt | ⟨lt, eq⟩
      · linarith only [t, g, mul_nonneg (sub_nonneg.mpr bz) h.le,
          mul_neg_of_pos_of_neg (sub_pos.mpr (bz.trans_lt c)) lt]
      · rw [eq, mul_zero, add_zero] at t
        linarith only [t, g, mul_pos (sub_pos.mpr lt) h]
    left; exact ite_eq_left ⟨bz, c, u⟩
  · have t : (A.2 - Z.2) * planarTurn A B C = (A.2 - B.2) * planarTurn C A Z +
        (A.2 - C.2) * planarTurn A B Z := by simp only [turn_eq]; ring
    have cz := le_of_not_gt c
    have u : 0 < planarTurn C A Z := by
      by_contra! n
      have g := mul_nonpos_of_nonneg_of_nonpos ab.le n
      have q' : planarTurn A B Z ≤ 0 := by grind
      linarith only [t, g, mul_pos (sub_pos.mpr za) h,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cz.trans za.le)) q']
    right; exact ite_eq_left ⟨cz, za, u⟩

private theorem triangle_ray (Z A B C : ℝ × ℝ) :
    -1 ≤ ray Z A B + ray Z B C + ray Z C A ∧
    (0 < planarTurn A B C → 0 ≤ ray Z A B + ray Z B C + ray Z C A) := by
  have low (P Q : ℝ × ℝ) : 0 ≤ ray Z P Q ∨ (ray Z P Q = -1 ∧ Q.2 ≤ Z.2 ∧ Z.2 < P.2) := by
    unfold ray; grind
  have a := low A B
  have b := low B C
  have c := low C A
  refine ⟨by grind, fun h => ?_⟩
  have h' := h
  rw [turn_rot] at h'
  have h'' := h'
  rw [turn_rot] at h''
  have := ray_turn (Z := Z) h
  have := ray_turn (Z := Z) h'
  have := ray_turn (Z := Z) h''
  grind

private theorem ray_pair (Z A B : ℝ × ℝ) :
    ray Z A B + ray Z B A ≤ 0 ∧
      (A.2 < Z.2 → Z.2 < B.2 → planarTurn A B Z = 0 → ray Z A B + ray Z B A = -1) := by
  have flip : planarTurn B A Z = -planarTurn A B Z := by simp only [turn_eq]; ring
  unfold ray
  grind

variable {V : Type*} [LinearOrder V] [Finite V] {F : V → V → V → Prop}
    {o p r x y i j : V} {f g : V → ℝ × ℝ}

omit [Finite V] in
private theorem ray_sum (H : Ordered F o p r) (D : Realizes F o p r g f) (Z : ℝ × ℝ)
    (T : Finset (V × V × V)) (m : ∀ a b c, (a, b, c) ∈ T ↔ F a b c) :
    -1 ≤ ∑ t ∈ T, ray Z (f t.1) (f t.2.1) := by
  let rot (t : V × V × V) := (t.2.1, t.2.2, t.1)
  have mem (t) (ht : t ∈ T) : rot t ∈ T := (m _ _ _).mpr (H.rot ((m _ _ _).mp ht))
  have cyc (l : V × V × V → ℤ) : ∑ t ∈ T, l (rot t) = ∑ t ∈ T, l t := by
    refine sum_bij (fun t _ => rot t) mem ?_ ?_ (fun _ _ => rfl)
    · intro t _ u _ h
      exact congrArg (fun z => rot (rot z)) h
    · exact fun t ht => ⟨rot (rot t), mem _ (mem _ ht), rfl⟩
  let L (t : V × V × V) := ray Z (f t.1) (f t.2.1)
  let R (t : V × V × V) := L t + L (rot t) + L (rot (rot t))
  let O : Finset (V × V × V) := {(o, p, r), (p, r, o), (r, o, p)}
  have sub : O ⊆ T := by
    intro t ht
    simp only [O, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (m _ _ _).mpr H.outer
    · exact (m _ _ _).mpr (H.rot H.outer)
    · exact (m _ _ _).mpr (H.rot (H.rot H.outer))
  have lower : (∑ _t ∈ O, (-1 : ℤ)) ≤ ∑ t ∈ T, R t := by
    refine le_trans (b := ∑ t ∈ O, R t) (sum_le_sum fun t _ => (triangle_ray Z _ _ _).1)
      (sum_le_sum_of_subset_of_nonneg sub ?_)
    rintro ⟨x, y, z⟩ ht hn
    have e := (m x y z).mp ht
    have n : ¬ Cyc o p r x y z := by simpa [O, Cyc] using hn
    exact (triangle_ray Z _ _ _).2 (D.pos e n)
  have no := H.ne H.outer
  have np := H.ne (H.rot H.outer)
  have nr := H.ne (H.rot (H.rot H.outer))
  have val : (∑ _t ∈ O, (-1 : ℤ)) = -3 := by simp [O, no, np, nr.symm]
  have twice : (∑ t ∈ T, L (rot (rot t))) = ∑ t ∈ T, L t :=
    (cyc (fun i => L (rot i))).trans (cyc L)
  unfold R at lower
  rw [val, sum_add_distrib, sum_add_distrib, twice, cyc L] at lower
  change -1 ≤ ∑ t ∈ T, L t
  omega

/-- No two different upward edges of a finite ordered triangular map realized with positive
bounded faces can meet at a point strictly between both pairs of endpoint heights. -/
theorem Realizes.unique_hit (D : Realizes F o p r g f) (H : Ordered F o p r)
    (e : Edge F x y) (d : Edge F i j) (a : (f x).2 < Z.2) (b : Z.2 < (f y).2)
    (c : (f i).2 < Z.2) (l : Z.2 < (f j).2)
    (u : planarTurn (f x) (f y) Z = 0) (v : planarTurn (f i) (f j) Z = 0) :
    x = i ∧ y = j := by
  classical
  let T := {t : V × V × V | F t.1 t.2.1 t.2.2}.toFinite.toFinset
  let E := {e : V × V | Edge F e.1 e.2}.toFinite.toFinset
  let L (t : V × V) := ray Z (f t.1) (f t.2)
  have mt (a b c) : (a, b, c) ∈ T ↔ F a b c := by simp [T]
  have me (a b) : (a, b) ∈ E ↔ Edge F a b := by simp [E]
  have lb : -1 ≤ ∑ t ∈ E, L t := by
    refine (ray_sum H D Z T mt).trans_eq ?_
    refine sum_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun t ht => (me _ _).mpr ⟨t.2.2, (mt _ _ _).mp ht⟩
    · rintro ⟨a, b, c⟩ ht ⟨i, j, k⟩ hu eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [H.unique ((mt _ _ _).mp ht) ((mt _ _ _).mp hu)]
    · rintro ⟨a, b⟩ ht
      obtain ⟨c, g⟩ := (me _ _).mp ht
      exact ⟨(a, b, c), (mt _ _ _).mpr g, rfl⟩
  have rev (t : V × V) (ht : t ∈ E) : t.swap ∈ E := (me _ _).mpr (H.rev ((me _ _).mp ht))
  have swap : (∑ t ∈ E, L t.swap) = ∑ t ∈ E, L t :=
    sum_bij (fun t _ => t.swap) rev (fun _ _ _ _ h => congrArg Prod.swap h)
      (fun t ht => ⟨t.swap, rev t ht, rfl⟩) (fun _ _ => rfl)
  by_contra ne
  have xy := H.ne e.choose_spec
  have ij := H.ne d.choose_spec
  have n₁ : x ≠ j := by intro h; rw [h] at a; exact a.not_ge l.le
  have n₂ : y ≠ i := by intro h; rw [h] at b; exact b.not_ge c.le
  let R (t : V × V) := L t + L t.swap
  let A : Finset (V × V) := {(x,y), (i,j), (y,x), (j,i)}
  have sub : A ⊆ E := by
    intro t ht
    simp only [A, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (me _ _).mpr e
    · exact (me _ _).mpr d
    · exact (me _ _).mpr (H.rev e)
    · exact (me _ _).mpr (H.rev d)
  have hi : ∑ t ∈ E, R t ≤ ∑ t ∈ A, R t :=
    sum_le_sum_of_subset_of_nonpos sub fun t _ _ => (ray_pair Z _ _).1
  have h₁ : L (x,y) + L (y,x) = -1 := (ray_pair Z _ _).2 a b u
  have h₂ : L (i,j) + L (j,i) = -1 := (ray_pair Z _ _).2 c l v
  have ne' : ¬ (y = j ∧ x = i) := fun h => ne h.symm
  have val : (∑ t ∈ A, R t) = -4 := by
    simp [A, xy, n₁, n₂, ij, ne, ne', n₂.symm, R]
    omega
  rw [val] at hi
  unfold R at hi
  rw [sum_add_distrib, swap] at hi
  omega

end SimpleGraph.UpwardFaces
