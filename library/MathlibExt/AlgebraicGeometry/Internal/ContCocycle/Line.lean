/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Basic
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Roots

/-!
# The line twisted by a cocycle with values in the roots of unity

Let `T` be a scheme over a field, `ζ` a primitive `n`-th root of unity in this field, `p : W ⟶ T` a
morphism and `c` a cocycle for `p` with values in `ℤ/n`. The functions on `W` that `c` transforms by
powers of `ζ` are the sections of the line on `T` twisted by `c` (`IsSection`). The primitives of
`c` are the exponents of the sections whose `n`-th power is `1` (`HasPrimitive.isSection`,
`IsSection.hasPrimitive`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ContCocycle

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] (ζ : K)

section Section

variable {W T : Scheme.{u}} {p : W ⟶ T} (c : ContCocycle p (ZMod n)) (t : T ⟶ Spec (.of K))

-- The opposite of a cocycle: its values are the opposites of the values of the given cocycle.
def neg {M : Type*} [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
    (c : ContCocycle p M) : ContCocycle p M where
  val a b h := - c.val a b h
  val_comp t a b h h' := by rw [c.val_comp t a b h]; rfl
  val_add a b d h h' := by rw [← c.val_add a b d h h', neg_add]

-- Let `p : W ⟶ T` be a morphism of schemes over a field `K`, `ζ` an element of `K`, and `c` a
-- cocycle for `p` with values in `ℤ/n`. The function `s` on `W` is a section of the line on `T`
-- twisted by `c`: for all points `a` and `b` of `W` over the same point of `T` and every function
-- `e = ζ ^ (c a b)`, one has `b^* s = e * a^* s`.
def IsSection (s : Γ(W, ⊤)) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ W) (h : a ≫ p = b ≫ p) (e : Γ(Z, ⊤)),
    IsRootFn ζ (a ≫ p ≫ t) (c.val a b h) e → b.appTop.hom s = e * a.appTop.hom s

variable {c t ζ}

omit [NeZero n] in
lemma IsSection.comap {W' T' : Scheme.{u}} {p' : W' ⟶ T'} (g : W' ⟶ W) (f : T' ⟶ T)
    (w : p' ≫ f = g ≫ p) {s : Γ(W, ⊤)} (hs : IsSection ζ c t s) :
    IsSection ζ (c.comap g f w) (f ≫ t) (g.appTop.hom s) := by
  intro Z a b h e he
  have h1 : (a ≫ g) ≫ p ≫ t = a ≫ p' ≫ f ≫ t := by rw [Category.assoc, reassoc_of% w]
  have := hs (a ≫ g) (b ≫ g) (by rw [Category.assoc, Category.assoc, ← w, reassoc_of% h]) e (by
    rw [h1]
    exact he)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
  exact this

omit [NeZero n] in
lemma IsSection.add {s s' : Γ(W, ⊤)} (hs : IsSection ζ c t s) (hs' : IsSection ζ c t s') :
    IsSection ζ c t (s + s') := fun Z a b h e he ↦ by
  rw [map_add, map_add, hs a b h e he, hs' a b h e he, mul_add]

omit [NeZero n] in
lemma IsSection.appTop_mul {s : Γ(W, ⊤)} (hs : IsSection ζ c t s) (r : Γ(T, ⊤)) :
    IsSection ζ c t (p.appTop.hom r * s) := fun Z a b h e he ↦ by
  have h1 : b.appTop.hom (p.appTop.hom r) = a.appTop.hom (p.appTop.hom r) := by
    have : (b ≫ p).appTop.hom r = (a ≫ p).appTop.hom r := by rw [h]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    exact this
  rw [map_mul, map_mul, hs a b h e he, h1]
  ring

omit [NeZero n] in
lemma IsSection.zero : IsSection ζ c t 0 := fun Z a b h e he ↦ by
  rw [map_zero, map_zero, mul_zero]

omit [NeZero n] in
lemma IsSection.sum {ι : Type*} {S : Finset ι} {s : ι → Γ(W, ⊤)}
    (hs : ∀ i ∈ S, IsSection ζ c t (s i)) : IsSection ζ c t (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSection.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hs i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

variable (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n)

include hn hζ in
lemma IsSection.mul_neg {s s' : Γ(W, ⊤)} (hs : IsSection ζ c t s) (hs' : IsSection ζ c.neg t s')
    ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ W) (h : a ≫ p = b ≫ p) :
    a.appTop.hom (s * s') = b.appTop.hom (s * s') := by
  obtain ⟨e, he⟩ := exists_isRootFn hζ (a ≫ p ≫ t) (c.val a b h)
  obtain ⟨e', he'⟩ := exists_isRootFn hζ (a ≫ p ≫ t) (c.neg.val a b h)
  have h1 := he.mul hζ he'
  have h2 : c.val a b h + c.neg.val a b h = 0 := add_neg_cancel _
  rw [h2] at h1
  have h3 := h1.unique hn isRootFn_zero
  rw [map_mul, map_mul, hs a b h e he, hs' a b h e' he']
  linear_combination -(a.appTop.hom s * a.appTop.hom s') * h3

omit [NeZero n] in
include hζ in
lemma IsSection.pow {s : Γ(W, ⊤)} (hs : IsSection ζ c t s) ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ W)
    (h : a ≫ p = b ≫ p) : a.appTop.hom (s ^ n) = b.appTop.hom (s ^ n) := by
  obtain ⟨e, he⟩ := exists_isRootFn hζ (a ≫ p ≫ t) (c.val a b h)
  rw [map_pow, map_pow, hs a b h e he, mul_pow, he.1, one_mul]

include hn hζ in
-- The exponential of a primitive is a section.
lemma HasPrimitive.isSection {f : C(W, ZMod n)} (hf : c.HasPrimitive f) {s : Γ(W, ⊤)}
    (hs : IsRootFn ζ (p ≫ t) f s) : IsSection ζ c t s := by
  intro Z a b h e he
  have h1 := he.mul hζ (hs.comp a)
  have h2 := hs.comp b
  have h3 : c.val a b h + f.comp a.base.hom = f.comp b.base.hom := by rw [hf a b h, sub_add_cancel]
  rw [h3] at h1
  have h4 : a ≫ p ≫ t = b ≫ p ≫ t := by rw [reassoc_of% h]
  rw [← h4] at h2
  exact h2.unique hn h1

include hζ in
-- A function whose exponential is a section is a primitive.
lemma IsSection.hasPrimitive {f : C(W, ZMod n)} {s : Γ(W, ⊤)} (h : IsSection ζ c t s)
    (hs : IsRootFn ζ (p ≫ t) f s) : c.HasPrimitive f := by
  intro Z a b hab
  obtain ⟨e, he⟩ := exists_isRootFn hζ (a ≫ p ≫ t) (c.val a b hab)
  have h1 := h a b hab e he
  have h2 := he.mul hζ (hs.comp a)
  rw [← h1] at h2
  have h4 : a ≫ p ≫ t = b ≫ p ≫ t := by rw [reassoc_of% hab]
  have h3 := hs.comp b
  rw [← h4] at h3
  rw [h3.injective hζ h2, add_sub_cancel_right]

end Section

end AlgebraicGeometry.ContCocycle
