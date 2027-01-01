/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.Linking
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intersection on a cylinder whose two end circles are traversed twice

The integral boundary is twice the difference of the end cores. Modulo two the boundary
vanishes, and two edge cochains closed on the triangles pair by multiplying their periods
on each core. Neither the vertices nor their images need be distinct.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking

open Finset

/-- A triangulated cylinder with `n` rows of squares and `2m` columns. On each of the two
boundary rows the second half of the parametrization repeats the first. -/
structure Cylinder where
  n : ℕ
  m : ℕ
  pt : ℕ → ℕ → Space
  seam : ∀ i, pt i (m + m) = pt i 0
  double : ∀ i, i = 0 ∨ i = n → ∀ j, pt i (m + j) = pt i j

namespace Cylinder

variable (B : Cylinder) {R : Type} [AddCommGroup R]

/-- Sum with signs `+` and `-` over the two triangles of each grid square. -/
def area (w : Space → Space → Space → R) : R :=
  ∑ i ∈ range B.n, ∑ j ∈ range (B.m + B.m),
    (w (B.pt i j) (B.pt (i+1) j) (B.pt (i+1) (j+1)) -
      w (B.pt i j) (B.pt i (j+1)) (B.pt (i+1) (j+1)))

/-- Test a predicate on both ordered triangles of every grid square. -/
def Faces (P : Space → Space → Space → Prop) : Prop :=
  ∀ i < B.n, ∀ j < B.m + B.m,
    P (B.pt i j) (B.pt (i+1) j) (B.pt (i+1) (j+1)) ∧
    P (B.pt i j) (B.pt i (j+1)) (B.pt (i+1) (j+1))

/-- Sum an edge cochain along the first half of row `i`, a closed core for `i = 0, n`. -/
def period (i : ℕ) (u : Space → Space → R) : R :=
  ∑ j ∈ range B.m, u (B.pt i j) (B.pt i (j+1))

/-- The alternating coboundary on a triangle. -/
def cob (u : Space → Space → R) (x y z : Space) : R := u y z - u x z + u x y

/-- Equality on the actual triangles suffices for equality of integrals. -/
theorem area_congr {w v : Space → Space → Space → R}
    (h : B.Faces (fun x y z ↦ w x y z = v x y z)) : B.area w = B.area v := by
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h₁, h₂⟩ := h i (mem_range.mp hi) j (mem_range.mp hj)
  exact congrArg₂ (· - ·) h₁ h₂

private lemma cancel_sides (x y : ℕ → R) (f : ℕ → R) (n : ℕ) (hf : f n = f 0) :
    ∑ j ∈ range n, ((x j - y j) + (f j - f (j+1))) =
      (∑ j ∈ range n, x j) - ∑ j ∈ range n, y j := by
  have e := sum_range_sub f n
  rw [hf, sub_self, sum_sub_distrib] at e
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sub_eq_zero.mp e, sub_self, add_zero]

/-- A cylinder with twice traversed ends has boundary twice the difference of its cores. -/
theorem area_cob (u : Space → Space → R) :
    B.area (cob u) = (B.period B.n u + B.period B.n u) - (B.period 0 u + B.period 0 u) := by
  let w := fun i j ↦ u (B.pt i j) (B.pt i (j+1))
  let r := fun i ↦ ∑ j ∈ range (B.m+B.m), w i j
  have h (i : ℕ) (hi : i = 0 ∨ i = B.n) : r i = B.period i u + B.period i u := by
    unfold r
    rw [sum_range_add]
    simp only [w, Nat.add_assoc, B.double i hi, period]
  rw [← h B.n (Or.inr rfl), ← h 0 (Or.inl rfl), ← sum_range_sub r B.n]
  refine sum_congr rfl fun i _ ↦ ?_
  let f := fun j ↦ u (B.pt i j) (B.pt (i+1) j)
  refine Eq.trans ?_ (cancel_sides (w (i+1)) (w i) f (B.m+B.m) (by simp [f, B.seam]))
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [cob, w, f]
  abel

/-- The coboundary of any edge cochain integrates to zero in characteristic two. -/
theorem area_cob_mod_two (u : Space → Space → ZMod 2) : B.area (cob u) = 0 := by
  rw [area_cob, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, sub_zero]

private abbrev Bit := ZMod 2

private def hEdge (u : Space → Space → Bit) (i j : ℕ) := u (B.pt i j) (B.pt i (j+1))

private def vEdge (u : Space → Space → Bit) (i j : ℕ) := u (B.pt i j) (B.pt (i+1) j)

private def pot (u : Space → Space → Bit) (i j : ℕ) :=
  (∑ k ∈ range i, B.vEdge u k 0) + ∑ k ∈ range j, B.hEdge u i k

private lemma horizontal (u : Space → Space → Bit) (i j : ℕ) :
    B.pot u i (j+1) - B.pot u i j = B.hEdge u i j := by
  unfold pot
  rw [sum_range_succ]
  abel

private lemma vertical {u : Space → Space → Bit}
    (hu : B.Faces (fun x y z ↦ cob u x y z = 0)) {i : ℕ} (hi : i < B.n)
    (j : ℕ) (hj : j ≤ B.m + B.m) :
    B.pot u (i+1) j - B.pot u i j = B.vEdge u i j := by
  induction j with
  | zero => simp only [pot, sum_range_succ, range_zero, sum_empty, add_zero, add_sub_cancel_left]
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := hu i hi j hj
    have h₃ := B.horizontal u i j
    have h₄ := B.horizontal u (i+1) j
    specialize ih (Nat.le_of_succ_le hj)
    unfold cob at h₁ h₂
    unfold hEdge at h₃ h₄
    unfold vEdge at ih ⊢
    linear_combination ih + h₄ - h₃ + h₁ - h₂

private lemma seam_pot {u : Space → Space → Bit}
    (hu : B.Faces (fun x y z ↦ cob u x y z = 0)) (i : ℕ) (hi : i ≤ B.n) :
    B.pot u i (B.m+B.m) = B.pot u i 0 := by
  induction i with
  | zero =>
    unfold pot
    rw [sum_range_add]
    simp only [hEdge, Nat.add_assoc, B.double 0 (Or.inl rfl), range_zero, sum_empty,
      CharTwo.add_self_eq_zero]
  | succ i ih =>
    have e := B.vertical hu hi (B.m+B.m) le_rfl
    rw [ih (Nat.le_of_succ_le hi), vEdge, B.seam, B.seam] at e
    exact sub_left_inj.mp (e.trans (B.vertical hu hi 0 (Nat.zero_le _)).symm)

private def row (u v : Space → Space → Bit) (i : ℕ) :=
  ∑ j ∈ range (B.m+B.m), B.pot u i j * B.hEdge v i j

private lemma end_row (u v : Space → Space → Bit) (i : ℕ) (hi : i = 0 ∨ i = B.n) :
    B.row u v i = B.period i u * B.period i v := by
  have hp (j : ℕ) : B.pot u i (B.m+j) = B.pot u i j + B.period i u := by
    unfold pot
    rw [sum_range_add]
    simp only [hEdge, Nat.add_assoc, B.double i hi, period]
    abel
  unfold row
  rw [sum_range_add, ← sum_add_distrib]
  unfold period
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hp]
  simp only [hEdge, Nat.add_assoc, B.double i hi, ← add_mul]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rfl

/-- On a twice-ended cylinder, the cup pairing of two mod-two edge cochains with zero
coboundary on all triangles is the sum of their two products of core periods. -/
theorem area_cup (u v : Space → Space → ZMod 2)
    (hu : B.Faces (fun x y z ↦ cob u x y z = 0))
    (hv : B.Faces (fun x y z ↦ cob v x y z = 0)) :
    B.area (fun x y z ↦ u x y * v y z) =
      B.period B.n u * B.period B.n v + B.period 0 u * B.period 0 v := by
  rw [← B.end_row u v B.n (Or.inr rfl), ← B.end_row u v 0 (Or.inl rfl),
    ← ZMod.neg_eq_self_mod_two (B.row u v 0), ← sub_eq_add_neg, ← sum_range_sub (B.row u v) B.n]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  let w := fun k j ↦ B.pot u k j * B.hEdge v k j
  let f := fun j ↦ B.pot u i j * B.vEdge v i j
  have hs : f (B.m+B.m) = f 0 := by
    simp only [f, B.seam_pot hu i hi'.le, vEdge, B.seam]
  refine Eq.trans ?_ (cancel_sides (w (i+1)) (w i) f (B.m+B.m) hs)
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h₁, h₂⟩ := hv i hi' j (mem_range.mp hj)
  unfold cob at h₁ h₂
  have e := B.vertical hu hi' j (mem_range.mp hj).le
  have d := B.horizontal u i j
  unfold vEdge at e
  unfold hEdge at d
  dsimp only [w, f, hEdge, vEdge]
  rw [← e, ← d]
  linear_combination B.pot u i j * (h₂ - h₁)

end Cylinder

end MathlibExt.Geometry.InscribedRectangles.Linking
