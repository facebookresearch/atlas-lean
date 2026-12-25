/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.PolyhedralParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The triple crossing relation

Use a product of two degree-three cochains on triples of points, centering both
comparisons at the same point. The sum over the three possible centers is locally
an exact cochain. A single primitive works on all sufficiently small simplices:
either a spatial coordinate isolates one of the three points, or one point has
strictly lowest height throughout the simplex.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder

open Finset

/-- The ordered configuration space, before removing the partial diagonals. -/
abbrev Triple := Space × Space × Space

private abbrev Bit := ZMod 2
private abbrev Colors := Fin 4 → Triple → Bit
private abbrev Two := Triple → Triple → Triple → Bit
private abbrev Three := Triple → Triple → Triple → Triple → Bit
private abbrev Five := Triple → Triple → Triple → Triple → Triple → Triple → Bit
private abbrev Six := Triple → Triple → Triple → Triple → Triple → Triple → Triple → Bit

private def D (f : Colors) : Three := fun a b c d ↦
  (f 0 b - f 0 a) * (f 1 c - f 1 b) * (f 2 d - f 2 c)

private def H (f g : Colors) : Two := fun a b c ↦
  (f 0 a - g 0 a) * (f 1 b - f 1 a) * (f 2 c - f 2 b) -
  (g 0 b - g 0 a) * (f 1 b - g 1 b) * (f 2 c - f 2 b) +
  (g 0 b - g 0 a) * (g 1 c - g 1 b) * (f 2 c - g 2 c)

private def join (u v : Three) : Six := fun a b c d e f g ↦ u a b c d * v d e f g

private def left (u : Two) (v : Three) : Five := fun a b c d e f ↦ u a b c * v c d e f

private def right (u : Three) (v : Two) : Five := fun a b c d e f ↦ u a b c d * v d e f

private def faces (u : Five) : Six := fun a b c d e f g ↦
  u b c d e f g - u a c d e f g + u a b d e f g - u a b c e f g +
    u a b c d f g - u a b c d e g + u a b c d e f

private lemma change_signs (u v : Colors) (a b c d : Triple) :
    H u v b c d - H u v a c d + H u v a b d - H u v a b c = D u a b c d - D v a b c d := by
  unfold H D
  ring

private lemma D_closed (u : Colors) (a b c d e : Triple) :
    D u b c d e - D u a c d e + D u a b d e - D u a b c e + D u a b c d = 0 := by
  unfold D
  ring

private lemma d_left (u v w : Colors) (a b c d e f g : Triple) :
    faces (left (H u v) (D w)) a b c d e f g =
      join (D u) (D w) a b c d e f g - join (D v) (D w) a b c d e f g := by
  unfold faces left join
  linear_combination D w d e f g * change_signs u v a b c d + H u v a b c * D_closed w c d e f g

private lemma d_right (u v w : Colors) (a b c d e f g : Triple) :
    faces (right (D u) (H v w)) a b c d e f g =
      join (D u) (D w) a b c d e f g - join (D u) (D v) a b c d e f g := by
  unfold faces right join
  linear_combination H v w e f g * D_closed u a b c d e - D u a b c d * change_signs v w d e f g

private def cmp (x y : Triple → Space) : Colors := fun i p ↦ cut (x p - y p) i
private def X : Triple → Space := Prod.fst
private def Y : Triple → Space := fun p ↦ p.2.1
private def Z : Triple → Space := fun p ↦ p.2.2
private abbrev A := cmp X Y
private abbrev B := cmp X Z
private abbrev C := cmp Y Z
private def flip (u : Colors) : Colors := fun i p ↦ 1 - u i p
private abbrev A' := flip (cmp Y X)
private abbrev B' := flip (cmp Z X)
private abbrev C' := cmp Z Y

private def hit (u : Colors) : Three := fun a b c d ↦ u 3 a * D u a b c d

private def total : Six := fun a b c d e f g ↦
  join (hit A) (hit B) a b c d e f g + join (hit (cmp Y X)) (hit C) a b c d e f g +
    join (hit C') (hit (cmp Z X)) a b c d e f g

private def base : Five := left (fun a b c ↦
  A 0 a * (A 1 b - A 1 a) * (A 2 c - A 2 b)) (D B)

private lemma d_base (a b c d e f g : Triple) :
    faces base a b c d e f g = join (D A) (D B) a b c d e f g := by
  have h := D_closed B c d e f g
  unfold faces base left join
  unfold D at *
  linear_combination (A 0 a * (A 1 b - A 1 a) * (A 2 c - A 2 b)) * h

private def gateY (p : Triple) := cmp Y X 3 p * C 3 p
private def gateZ (p : Triple) := C' 3 p * cmp Z X 3 p

private def changeY : Five := fun a b c d e f ↦
  left (H A' A) (D C) a b c d e f - right (D A) (H C B) a b c d e f

private def changeZ : Five := fun a b c d e f ↦
  left (H C' A) (D B) a b c d e f - right (D C') (H B' B) a b c d e f

private def primitive : Five := fun a b c d e f ↦ base a b c d e f +
  gateY a * changeY a b c d e f + gateZ a * changeZ a b c d e f

private lemma d_changeY (a b c d e f g : Triple) :
    faces changeY a b c d e f g =
      join (D A') (D C) a b c d e f g - join (D A) (D B) a b c d e f g := by
  have h₁ := d_left A' A C a b c d e f g
  have h₂ := d_right A C B a b c d e f g
  unfold faces at h₁ h₂ ⊢
  unfold changeY
  linear_combination h₁ - h₂

private lemma d_changeZ (a b c d e f g : Triple) :
    faces changeZ a b c d e f g =
      join (D C') (D B') a b c d e f g - join (D A) (D B) a b c d e f g := by
  have h₁ := d_left C' A B a b c d e f g
  have h₂ := d_right C' B' B a b c d e f g
  unfold faces at h₁ h₂ ⊢
  unfold changeZ
  linear_combination h₁ - h₂

private lemma d_primitive (a b c d e f g : Triple) :
    faces primitive a b c d e f g = join (D A) (D B) a b c d e f g +
      gateY a * (join (D A') (D C) a b c d e f g - join (D A) (D B) a b c d e f g) +
      gateZ a * (join (D C') (D B') a b c d e f g - join (D A) (D B) a b c d e f g) +
      (gateY b - gateY a) * changeY b c d e f g + (gateZ b - gateZ a) * changeZ b c d e f g := by
  rw [← d_changeY, ← d_changeZ, ← d_base]
  unfold faces primitive
  ring

/-- A triple of patches is regular when a single point is strictly lowest throughout,
or when a spatial coordinate puts one point strictly on one side of both others. -/
def Regular (S : Set Triple) : Prop :=
  (∀ p ∈ S, p.1 3 < p.2.1 3 ∧ p.1 3 < p.2.2 3) ∨
  (∀ p ∈ S, p.2.1 3 < p.1 3 ∧ p.2.1 3 < p.2.2 3) ∨
  (∀ p ∈ S, p.2.2 3 < p.1 3 ∧ p.2.2 3 < p.2.1 3) ∨
  ∃ i : Fin 4, i < 3 ∧ ∃ s : ℤ,
    (∀ p ∈ S, cut (p.1 - p.2.1) i = s ∧ cut (p.1 - p.2.2) i = s ∧
      cut (p.2.1 - p.1) i = 1 - s ∧ cut (p.2.2 - p.1) i = 1 - s) ∨
    (∀ p ∈ S, cut (p.1 - p.2.1) i = s ∧ cut (p.2.2 - p.2.1) i = s ∧
      cut (p.2.1 - p.1) i = 1 - s ∧ cut (p.2.1 - p.2.2) i = 1 - s) ∨
    (∀ p ∈ S, cut (p.1 - p.2.2) i = s ∧ cut (p.2.1 - p.2.2) i = s ∧
      cut (p.2.2 - p.1) i = 1 - s ∧ cut (p.2.2 - p.2.1) i = 1 - s)

private lemma D_flip (u : Colors) : D (flip u) = D u := by
  funext a b c d
  unfold D flip
  rw [show (1 - u 0 b) - (1 - u 0 a) = -(u 0 b - u 0 a) by ring,
    show (1 - u 1 c) - (1 - u 1 b) = -(u 1 c - u 1 b) by ring,
    show (1 - u 2 d) - (1 - u 2 c) = -(u 2 d - u 2 c) by ring]
  simp only [ZMod.neg_eq_self_mod_two]

private def Flat (S : Set Triple) (i : Fin 4) (s : Bit) (u : Colors) : Prop :=
  ∀ p ∈ S, u i p = s

private lemma flat_D {S : Set Triple} {i : Fin 4} {s : Bit} {u : Colors}
    (hi : i < 3) (h : Flat S i s u) ⦃a b c d : Triple⦄
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : D u a b c d = 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [D, h _ ha, h _ hb, h _ hc, h _ hd, sub_self, mul_zero, zero_mul]

private lemma flat_H {S : Set Triple} {i : Fin 4} {s : Bit} {u v : Colors}
    (hi : i < 3) (h : Flat S i s u) (g : Flat S i s v) ⦃a b c : Triple⦄
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : H u v a b c = 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [H, h _ ha, h _ hb, h _ hc, g _ ha, g _ hb, g _ hc, sub_self, mul_zero,
      zero_mul, add_zero]

private lemma order_bits {x y : Triple → Space} {p : Triple} (h : x p 3 < y p 3) :
    cmp x y 3 p = 1 ∧ cmp y x 3 p = 0 := by
  simp [cmp, cut, sub_neg, h, h.not_gt]

private lemma local_relation {S : Set Triple} (h : Regular S) {a b c d e f g : Triple}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) :
    total a b c d e f g = faces primitive a b c d e f g := by
  rw [d_primitive]
  unfold total gateY gateZ join hit
  rw [← D_flip (cmp Y X), ← D_flip (cmp Z X)]
  rcases h with h | h | h | ⟨i, hi, s, h | h | h⟩
  · have hy := fun p hp ↦ order_bits (x := X) (y := Y) (p := p) (h p hp).1
    have hz := fun p hp ↦ order_bits (x := X) (y := Z) (p := p) (h p hp).2
    simp only [A, B, (hy a ha).1, (hy a ha).2, (hy b hb).2, (hz a ha).2, (hz b hb).2,
      (hz d hd).1, (hz d hd).2, mul_zero, zero_mul, one_mul, sub_self, add_zero]
  · have hx := fun p hp ↦ order_bits (x := Y) (y := X) (p := p) (h p hp).1
    have hz := fun p hp ↦ order_bits (x := Y) (y := Z) (p := p) (h p hp).2
    simp only [A, C, C', (hx a ha).2, (hx a ha).1, (hx b hb).1, (hz a ha).1,
      (hz b hb).1, (hz d hd).1, (hz a ha).2, (hz b hb).2, zero_mul,
      one_mul, sub_self, add_zero, zero_add, A']
    ring
  · have hx := fun p hp ↦ order_bits (x := Z) (y := X) (p := p) (h p hp).1
    have hy := fun p hp ↦ order_bits (x := Z) (y := Y) (p := p) (h p hp).2
    simp only [B, C, C', (hx d hd).2, (hx a ha).1, (hx b hb).1, (hx d hd).1,
      (hy a ha).1, (hy b hb).1, (hy a ha).2, (hy b hb).2, (hy d hd).2, mul_zero, zero_mul,
      one_mul, sub_self, add_zero, zero_add, B']
    ring
  · have h₁ : Flat S i s A := fun p hp ↦ congrArg Int.cast (h p hp).1
    have h₂ : Flat S i s B := fun p hp ↦ congrArg Int.cast (h p hp).2.1
    have h₃ : Flat S i s A' := by
      intro p hp
      simp only [A', flip, cmp, X, Y, (h p hp).2.2.1, Int.cast_sub, Int.cast_one, sub_sub_cancel]
    have h₄ : Flat S i s B' := by
      intro p hp
      simp only [B', flip, cmp, X, Z, (h p hp).2.2.2, Int.cast_sub, Int.cast_one, sub_sub_cancel]
    simp only [changeY, changeZ, left, right, flat_D hi h₁ ha hb hc hd,
      flat_D hi h₁ hb hc hd he, flat_D hi h₂ hd he hf hg,
      flat_D hi h₃ ha hb hc hd, flat_D hi h₄ hd he hf hg, flat_H hi h₃ h₁ hb hc hd,
      flat_H hi h₄ h₂ he hf hg, zero_mul, mul_zero, sub_zero, add_zero, A', B']
  · have h₁ : Flat S i s A := fun p hp ↦ congrArg Int.cast (h p hp).1
    have h₂ : Flat S i s C' := fun p hp ↦ congrArg Int.cast (h p hp).2.1
    have h₃ : Flat S i (1 - (s : Bit)) C := by
      intro p hp
      simp only [C, cmp, Y, Z, (h p hp).2.2.2, Int.cast_sub, Int.cast_one]
    simp only [changeY, changeZ, left, right, flat_D hi h₁ ha hb hc hd,
      flat_D hi h₁ hb hc hd he, flat_D hi h₂ ha hb hc hd, flat_D hi h₂ hb hc hd he,
      flat_D hi h₃ hd he hf hg, flat_H hi h₂ h₁ hb hc hd, zero_mul, mul_zero, sub_zero, add_zero]
  · have h₁ : Flat S i s B := fun p hp ↦ congrArg Int.cast (h p hp).1
    have h₂ : Flat S i s C := fun p hp ↦ congrArg Int.cast (h p hp).2.1
    have h₃ : Flat S i (1 - (s : Bit)) C' := by
      intro p hp
      simp only [C', cmp, Y, Z, (h p hp).2.2.2, Int.cast_sub, Int.cast_one]
    simp only [changeY, changeZ, left, right, flat_D hi h₁ hd he hf hg,
      flat_D hi h₂ hd he hf hg, flat_D hi h₃ ha hb hc hd, flat_D hi h₃ hb hc hd he,
      flat_H hi h₂ h₁ he hf hg, zero_mul, mul_zero, sub_zero, add_zero]

/-! ## Integration on products of triangles

For each shuffle we insert the two steps of a triangle, in order, into a simplex.
Inserting at slots `i ≤ j` (counting preceding steps of the original simplex) gives
sign `(-1)^(i+j)`. We keep these signs so the cancellations in the two boundary
formulas work over the integers as well.
-/

private abbrev Pair := Space × Space
private abbrev Four := Pair → Pair → Pair → Pair → Pair → Bit
private abbrev ThreeP := Pair → Pair → Pair → Pair → Bit
private abbrev TwoS := Space → Space → Space → Bit

private def s₆ (w : Six) (a b c d e : Pair) (x y z : Space) :=
  w (a.1,a.2,x) (a.1,a.2,y) (a.1,a.2,z) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) +
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) (e.1,e.2,z) +
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (d.1,d.2,y) (d.1,d.2,z) (e.1,e.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (d.1,d.2,y) (e.1,e.2,y) (e.1,e.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (e.1,e.2,x) (e.1,e.2,y) (e.1,e.2,z)

private def s₅ (w : Five) (a b c d : Pair) (x y z : Space) :=
  w (a.1,a.2,x) (a.1,a.2,y) (a.1,a.2,z) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) -
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) +
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) -
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (b.1,b.2,z) (c.1,c.2,z) (d.1,d.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (c.1,c.2,z) (d.1,d.2,z) -
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (d.1,d.2,y) (d.1,d.2,z) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (d.1,d.2,y) (d.1,d.2,z)

private def t₅ (w : Five) (a b c d e : Pair) (x y : Space) :=
  w (a.1,a.2,x) (a.1,a.2,y) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) -
  w (a.1,a.2,x) (b.1,b.2,x) (b.1,b.2,y) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (c.1,c.2,y) (d.1,d.2,y) (e.1,e.2,y) -
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (d.1,d.2,y) (e.1,e.2,y) +
  w (a.1,a.2,x) (b.1,b.2,x) (c.1,c.2,x) (d.1,d.2,x) (e.1,e.2,x) (e.1,e.2,y)

private def s₄ (w : Four) (a b c x y z : Space) :=
  w (a,x) (a,y) (a,z) (b,z) (c,z) - w (a,x) (a,y) (b,y) (b,z) (c,z) +
  w (a,x) (a,y) (b,y) (c,y) (c,z) + w (a,x) (b,x) (b,y) (b,z) (c,z) -
  w (a,x) (b,x) (b,y) (c,y) (c,z) + w (a,x) (b,x) (c,x) (c,y) (c,z)

private def s₃ (w : ThreeP) (a b x y z : Space) :=
  w (a,x) (a,y) (a,z) (b,z) - w (a,x) (a,y) (b,y) (b,z) + w (a,x) (b,x) (b,y) (b,z)

private def t₃ (w : ThreeP) (a b c x y : Space) :=
  w (a,x) (a,y) (b,y) (c,y) - w (a,x) (b,x) (b,y) (c,y) + w (a,x) (b,x) (c,x) (c,y)

private def dP (u : ThreeP) : Four := fun a b c d e ↦
  u b c d e - u a c d e + u a b d e - u a b c e + u a b c d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Normalize the seven signed faces of each of the fifteen shuffles together.
private lemma shuffle₆ (w : Five) (a b c d e : Pair) (x y z : Space) :
    s₆ (faces w) a b c d e x y z =
      dP (fun i j k l ↦ s₅ w i j k l x y z) a b c d e + cob (t₅ w a b c d e) x y z := by
  unfold s₆ faces dP s₅ cob t₅
  ring1

private lemma shuffle₄ (w : ThreeP) (a b c x y z : Space) :
    s₄ (dP w) a b c x y z =
      cob (fun i j ↦ s₃ w i j x y z) a b c + cob (t₃ w a b c) x y z := by
  unfold s₄ dP cob s₃ t₃
  ring1

private lemma add_integral (P : Cylinder) (f g : TwoS) :
    P.area (fun a b c ↦ f a b c + g a b c) = P.area f + P.area g := by
  simp only [area, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  abel

private lemma sub_integral (P : Cylinder) (f g : TwoS) :
    P.area (fun a b c ↦ f a b c - g a b c) = P.area f - P.area g := by
  simp only [area, ← sum_sub_distrib]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  abel

private lemma mul_integral (P : Cylinder) (f : TwoS) (v : Bit) :
    P.area (fun a b c ↦ v * f a b c) = v * P.area f := by
  simp only [area, mul_sum, mul_sub]

private lemma integral_mul (P : Cylinder) (f : TwoS) (v : Bit) :
    P.area (fun a b c ↦ f a b c * v) = P.area f * v := by
  simp only [area, sum_mul, sub_mul]

private lemma integral_comm (P Q : Cylinder) (f : Space → Space → Space → TwoS) :
    P.area (fun a b c ↦ Q.area (f a b c)) =
      Q.area (fun p q r ↦ P.area (fun a b c ↦ f a b c p q r)) := by
  have swap (s : ℕ) (g : ℕ → ℕ → ℕ → Bit) :
      ∑ i ∈ range s, ∑ k ∈ range Q.n, ∑ l ∈ range (Q.m+Q.m), g i k l =
        ∑ k ∈ range Q.n, ∑ l ∈ range (Q.m+Q.m), ∑ i ∈ range s, g i k l := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  simp only [area, ← sum_sub_distrib]
  conv_lhs =>
    arg 2; ext i; rw [swap]
  rw [swap]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦
    sum_congr rfl fun j _ ↦ ?_
  abel

private def fold₆ (P : Cylinder) (w : Six) : Four := fun a b c d e ↦ P.area (s₆ w a b c d e)
private def fold₅ (P : Cylinder) (w : Five) : ThreeP := fun a b c d ↦ P.area (s₅ w a b c d)
private def fold₄ (P : Cylinder) (w : Four) : TwoS := fun a b c ↦ P.area (s₄ w a b c)

private lemma closed₆ (P : Cylinder) (w : Five) : fold₆ P (faces w) = dP (fold₅ P w) := by
  funext a b c d e
  have h : s₆ (faces w) a b c d e = fun x y z ↦
      dP (fun i j k l ↦ s₅ w i j k l x y z) a b c d e + cob (t₅ w a b c d e) x y z := by
    funext x y z
    exact shuffle₆ w a b c d e x y z
  unfold fold₆
  rw [h, add_integral, area_cob_mod_two, add_zero]
  simp only [dP, fold₅, add_integral, sub_integral]

private lemma closed₄ (P Q : Cylinder) (w : ThreeP) : P.area (fold₄ Q (dP w)) = 0 := by
  refine Eq.trans ?_ (P.area_cob_mod_two (fun a b ↦ Q.area (s₃ w a b)))
  congr 1
  funext a b c
  have h : s₄ (dP w) a b c = fun x y z ↦
      cob (fun i j ↦ s₃ w i j x y z) a b c + cob (t₃ w a b c) x y z := by
    funext x y z
    exact shuffle₄ w a b c x y z
  unfold fold₄
  rw [h, add_integral, area_cob_mod_two, add_zero]
  simp only [cob, add_integral, sub_integral]

private def productCell (w : Six) (a b c p q r x y z : Space) :=
  s₄ (fun i j k l m ↦ s₆ w i j k l m x y z) a b c p q r

private lemma fold_cell (P : Cylinder) (w : Six) (a b c p q r : Space) :
    s₄ (fold₆ P w) a b c p q r = P.area (productCell w a b c p q r) := by
  unfold productCell
  simp only [s₄, fold₆, add_integral, sub_integral]

private def edgeHit (a b p q r : Space) : Bit := prism crossing a b p q r

private lemma hit_eq (u v : Triple → Space) (a b c d : Triple) :
    hit (cmp u v) a b c d =
      (crossing (u a - v a) (u b - v b) (u c - v c) (u d - v d) : Bit) := by
  simp only [hit, D, cmp, crossing, Int.cast_mul, Int.cast_sub, mul_assoc]

-- In a nonzero shuffle the first three steps must include both steps of the
-- first outer triangle and exactly one step of the central triangle.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Each of the three products is expanded over all ninety shuffles.
private lemma product_formula (a b c p q r x y z : Space) :
    productCell total a b c p q r x y z =
      edgeHit a b p q r * edgeHit b c x y z + edgeHit p q a b c * edgeHit q r x y z +
      edgeHit x y p q r * edgeHit y z a b c := by
  have rep₁ (i j k : Space) : crossing i i j k = 0 := by simp [crossing]
  have rep₂ (i j k : Space) : crossing i j j k = 0 := by simp [crossing]
  have rep₃ (i j k : Space) : crossing i j k k = 0 := by simp [crossing]
  simp only [productCell, s₄, s₆, total, join, A, B, C, C', hit_eq, X, Y, Z, rep₁, rep₂, rep₃,
    Int.cast_zero, zero_mul, mul_zero, zero_add, add_zero, sub_zero, edgeHit, prism,
    Int.cast_add, Int.cast_sub]
  ring1

set_option maxHeartbeats 1000000 in
-- Check that the seven vertices of each shuffle lie in the given product of triangles.
private lemma product_exact (a b c p q r x y z : Space)
    (h : Regular ({a, b, c} ×ˢ {p, q, r} ×ˢ {x, y, z})) :
    productCell total a b c p q r x y z = productCell (faces primitive) a b c p q r x y z := by
  simp (disch := simp) only [productCell, s₄, s₆, local_relation h]

private lemma edge_integral (P : Cylinder) (a b : Space) : P.area (edgeHit a b) = P.flux a b := by
  simp only [flux, trace, area, edgeHit, Int.cast_sum, Int.cast_sub]

private def evaluate (P Q R : Cylinder) (w : Six) :=
  P.area (fun a b c ↦ Q.area (fun p q r ↦ R.area (productCell w a b c p q r)))

private lemma exact_zero (P Q R : Cylinder) (w : Five) : evaluate P Q R (faces w) = 0 := by
  have e := closed₄ P Q (fold₅ R w)
  rw [← closed₆] at e
  have h (a b c : Space) : s₄ (fold₆ R (faces w)) a b c =
      fun p q r ↦ R.area (productCell (faces w) a b c p q r) := by
    funext p q r
    exact fold_cell _ _ _ _ _ _ _ _
  unfold fold₄ at e
  simpa only [evaluate, h] using e

private lemma factor (P Q R : Cylinder) : evaluate P Q R total =
    P.area (fun a b c ↦ Q.flux a b * R.flux b c) +
    Q.area (fun p q r ↦ P.flux p q * R.flux q r) +
    R.area (fun x y z ↦ Q.flux x y * P.flux y z) := by
  have eh (P : Cylinder) (a b : Space) :
      P.area (fun x y z ↦ edgeHit a b x y z) = P.flux a b := edge_integral _ _ _
  have e (a b c p q r : Space) : R.area (productCell total a b c p q r) =
      edgeHit a b p q r * R.flux b c + edgeHit p q a b c * R.flux q r +
        R.area (fun x y z ↦ edgeHit x y p q r * edgeHit y z a b c) := by
    rw [show productCell total a b c p q r = _ from funext fun x ↦ funext fun y ↦
      funext fun z ↦ product_formula a b c p q r x y z]
    rw [add_integral, add_integral, mul_integral, mul_integral, eh, eh]
  unfold evaluate
  simp only [e, add_integral]
  congr 1
  · congr 1
    · simp only [integral_mul, eh]
    · rw [integral_comm]
      simp only [integral_mul, eh]
  · have h (a b c : Space) : Q.area (fun p q r ↦
        R.area (fun x y z ↦ edgeHit x y p q r * edgeHit y z a b c)) =
        R.area (fun x y z ↦ Q.flux x y * edgeHit y z a b c) := by
      rw [integral_comm]
      simp only [integral_mul, eh]
    simp only [h]
    rw [integral_comm]
    simp only [mul_integral, eh]

/-- Every product of three triangles satisfies the local separation test. -/
def RegularFaces (P Q R : Cylinder) : Prop :=
  P.Faces (fun a b c ↦ Q.Faces (fun p q r ↦ R.Faces (fun x y z ↦
    Regular ({a, b, c} ×ˢ {p, q, r} ×ˢ {x, y, z}))))

private lemma compare_cells (P Q R : Cylinder) (h : RegularFaces P Q R) :
    evaluate P Q R total = evaluate P Q R (faces primitive) := by
  have er (a b c p q r : Space) (hs : R.Faces (fun x y z ↦
      Regular ({a, b, c} ×ˢ {p, q, r} ×ˢ {x, y, z}))) :
      R.area (productCell total a b c p q r) = R.area (productCell (faces primitive) a b c p q r) :=
    R.area_congr fun i hi j hj ↦ ⟨product_exact _ _ _ _ _ _ _ _ _ (hs i hi j hj).1,
      product_exact _ _ _ _ _ _ _ _ _ (hs i hi j hj).2⟩
  have eq (a b c : Space) (hs : Q.Faces (fun p q r ↦ R.Faces (fun x y z ↦
      Regular ({a, b, c} ×ˢ {p, q, r} ×ˢ {x, y, z})))) :
      Q.area (fun p q r ↦ R.area (productCell total a b c p q r)) =
        Q.area (fun p q r ↦ R.area (productCell (faces primitive) a b c p q r)) :=
    Q.area_congr fun i hi j hj ↦ ⟨er a b c _ _ _ (hs i hi j hj).1, er a b c _ _ _ (hs i hi j hj).2⟩
  exact P.area_congr fun i hi j hj ↦ ⟨eq _ _ _ (h i hi j hj).1, eq _ _ _ (h i hi j hj).2⟩

/-- For pairwise separated cylinders with regular face triples, the sum of the products of
the two outgoing links at each upper core equals the corresponding sum at the lower cores. -/
theorem triple_parity {P Q R : Cylinder} (h : RegularFaces P Q R)
    (hpq : P.Apart Q) (hpr : P.Apart R) (hqp : Q.Apart P) (hqr : Q.Apart R)
    (hrp : R.Apart P) (hrq : R.Apart Q) :
    P.period P.n Q.flux * P.period P.n R.flux + Q.period Q.n P.flux * Q.period Q.n R.flux +
      R.period R.n Q.flux * R.period R.n P.flux =
    P.period 0 Q.flux * P.period 0 R.flux + Q.period 0 P.flux * Q.period 0 R.flux +
      R.period 0 Q.flux * R.period 0 P.flux := by
  have e := (compare_cells P Q R h).trans (exact_zero P Q R primitive)
  rw [factor, area_cup _ _ _ (flux_closed hpq) (flux_closed hpr),
    area_cup _ _ _ (flux_closed hqp) (flux_closed hqr),
    area_cup _ _ _ (flux_closed hrq) (flux_closed hrp)] at e
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  linear_combination e

end MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder
