/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/CategoryTheory/Sites/Continuous.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import MathlibExt.CategoryTheory.Filtered.SpanCocones

/-!
# Span cocones and coequalizers under equivalences
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-- A morphism `f : x ⟶ y` of `B` followed by the transport along `e` of a morphism out of
`e.inverse.obj y` is the transport of a single morphism out of `e.inverse.obj x`. -/
public theorem comp_counitInv_app_map_assoc.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) {x y : B} (f : x ⟶ y) {W : A} (a : e.inverse.obj y ⟶ W) :
    f ≫ e.counitInv.app y ≫ e.functor.map a
      = e.counitInv.app x ≫ e.functor.map (e.inverse.map f ≫ a) := by
  simp

/-- If every span in `A` can be completed to a commutative square, then so can every span in a
category `B` equivalent to `A`. -/
public theorem hasSpanCocone_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasSpanCocone A) : HasSpanCocone B := by
  intro x y z f g
  obtain ⟨W, a, b, hab⟩ := h (e.inverse.map f) (e.inverse.map g)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map a,
    e.counitInv.app z ≫ e.functor.map b, by
      rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hab]⟩

/-- If every parallel pair in `A` can be coequalized, then so can every parallel pair in a
category `B` equivalent to `A`. -/
public theorem hasCoequalizingHom_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasCoequalizingHom A) : HasCoequalizingHom B := by
  intro x y a b
  obtain ⟨W, c, hc⟩ := h (e.inverse.map a) (e.inverse.map b)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map c, by
    rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hc]⟩
