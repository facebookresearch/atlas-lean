/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Products with prescribed conjugacy classes

A list prescribes one conjugacy class per factor. Permuting the prescriptions or conjugating the
whole product does not change the set of possible products. In particular multiplicity is
preserved: this is a stronger conclusion than membership in a normal closure.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

variable {G : Type*} [Group G]

/-- `ConjProduct l z` means `z` is a product of one conjugate of each entry, in list order. -/
public inductive ConjProduct : List G → G → Prop
  | nil : ConjProduct [] 1
  | cons {g h x : G} {gs : List G} (hh : IsConj g h) (hx : ConjProduct gs x) :
      ConjProduct (g :: gs) (h * x)

private theorem conjugated (g t : G) : IsConj g (t * g * t⁻¹) := isConj_iff.mpr ⟨t, rfl⟩

private theorem unpack {g z : G} {gs : List G} (h : ConjProduct (g :: gs) z) :
    ∃ a b, IsConj g a ∧ ConjProduct gs b ∧ a * b = z := by
  cases h with | cons ha hb => exact ⟨_, _, ha, hb, rfl⟩

private theorem exchange {a b z : G} {gs : List G} (h : ConjProduct (a :: b :: gs) z) :
    ConjProduct (b :: a :: gs) z := by
  obtain ⟨x, z', hx, hz', rfl⟩ := unpack h
  obtain ⟨y, r, hy, hr, rfl⟩ := unpack hz'
  rw [show x * (y * r) = y * ((y⁻¹ * x * y) * r) by group]
  exact .cons hy (.cons (hx.trans (by simpa using conjugated x y⁻¹)) hr)

/-- The prescribed conjugacy classes may be reordered without changing the product they can
represent. The representatives need not stay fixed: swapping adjacent classes replaces `x * y`
by `y * (y⁻¹ * x * y)`. -/
public theorem ConjProduct.perm {l r : List G} {z : G} (hz : ConjProduct l z) (h : l.Perm r) :
    ConjProduct r z := by
  induction h generalizing z with
  | nil => exact hz
  | cons a _ ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := unpack hz
    exact .cons hx (ih hy)
  | swap => exact exchange hz
  | trans _ _ h₁ h₂ => exact h₂ (h₁ hz)

/-- Conjugate the entire product, leaving the prescribed classes unchanged. -/
public theorem ConjProduct.conj {l : List G} {z : G} (h : ConjProduct l z) (t : G) :
    ConjProduct l (t * z * t⁻¹) := by
  induction h with
  | nil => simpa using (ConjProduct.nil (G := G))
  | cons hh _ ih =>
    rw [← conj_mul]
    exact .cons (hh.trans (conjugated _ _)) ih

private theorem append_products {l r : List G} {a z : G} (h : ConjProduct l a)
    (hz : ConjProduct r z) : ConjProduct (l ++ r) (a * z) := by
  induction h with
  | nil => simpa using hz
  | cons hh _ ih => simpa [mul_assoc] using ConjProduct.cons hh ih

/-- Substitute a factorization for the head of a prescribed product. -/
public theorem ConjProduct.substitute {a x : G} {l r : List G} (h : ConjProduct (a :: r) x)
    (ha : ConjProduct l a) : ConjProduct (l ++ r) x := by
  obtain ⟨a', z, hc, hz, rfl⟩ := unpack h
  obtain ⟨t, ht⟩ := isConj_iff.mp hc
  exact append_products (ht ▸ ha.conj t) hz

/-- Isolate a distinguished boundary from a total product equal to one. -/
public theorem ConjProduct.isolate {a : G} {l : List G} (h : ConjProduct (a :: l) 1) :
    ConjProduct l a⁻¹ := by
  obtain ⟨x, y, hx, hy, he⟩ := unpack h
  obtain ⟨t, rfl⟩ := isConj_iff.mp hx
  have heq : y = (t * a * t⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right he
  simpa [heq, mul_assoc] using hy.conj t⁻¹

/-- Identity prescriptions at the front may be dropped, without introducing additional factors. -/
public theorem ConjProduct.drop_units {l r : List G} {z : G} (h : ConjProduct (l ++ r) z)
    (hu : ∀ t ∈ l, t = 1) : ConjProduct r z := by
  induction l generalizing z with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨b, x, hconj, hh, rfl⟩ := unpack h
    have ha := hu a List.mem_cons_self
    obtain ⟨t, ht⟩ := isConj_iff.mp hconj
    have hb : b = 1 := by simpa [ha] using ht.symm
    simpa [hb] using ih hh (fun t ht ↦ hu t (List.mem_cons_of_mem _ ht))

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
