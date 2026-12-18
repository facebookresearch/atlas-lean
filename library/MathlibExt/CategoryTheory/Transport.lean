/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-!
# Generic category transport and pasting helpers

This module provides category-generic utilities for transporting morphisms along
equalities of objects via `eqToHom` and for pasting heterogeneous equalities.
The lemmas apply to any category, not just bicategories, and their canonical
home is this generic module; the bicategory-specific path remains as a
compatibility re-export. They cover patterns arising in
`Bicategory.Duality.Coop.Coherence` / `Pseudofunctor.Duality.Bridges`.

## Main results

- `eqToHom_conj_inj`: conjugation by `eqToHom` is injective.
- `eqToHom_regroup`: reassociate adjacent endpoint transports.
- `eqToHom_conj_comp`: compose conjugated equalities, cancelling middle.
- `Iso.conj_sq`: transport iso square by conjugation with inverses.
- `fullPasting₂_heq`: transport five-factor pasting across equalities.
- `groupedPasting₃_heq`: transport three grouped pasting packets.

The proofs of `fullPasting₂_heq` and `groupedPasting₃_heq` generalize the
`CategoryTheory.Coop.*` variants in `Coop.Coherence`.

## Compatibility

* `MathlibExt.CategoryTheory.Bicategory.Transport` re-exports this file as a public
  compatibility shim, so `import MathlibExt.CategoryTheory.Bicategory.Transport` continues
  to elaborate.
* `CategoryTheory.Coop.fullPasting₂_heq` and `groupedPasting₃_heq` remain as short wrappers
  around the generic lemmas.

-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

/-- Conjugating a morphism by endpoint transports is injective.

If `eqToHom e ≫ f ≫ eqToHom e' = eqToHom e ≫ g ≫ eqToHom e'`
then `f = g`. -/
lemma eqToHom_conj_inj {C : Type u} [Category.{v} C] {W X Y Z : C}
    (e : W = X) (e' : Y = Z) {f g : X ⟶ Y}
    (h : eqToHom e ≫ f ≫ eqToHom e' = eqToHom e ≫ g ≫ eqToHom e') : f = g := by
  subst e
  subst e'
  simpa using h

/-- Reassociate two adjacent endpoint transports around a morphism.

The endpoint equalities are explicit because this lemma is normally applied
with `exact`, at default transparency, when the goal contains definitionally
equal but syntactically different object expressions. -/
lemma eqToHom_regroup {C : Type u} [Category.{v} C] {V W X Y Z Z' : C} (f : X ⟶ Y)
    (a : V = W) (p : W = X) (q : Y = Z) (b : Z = Z') (p' : V = X) (q' : Y = Z') :
    eqToHom p' ≫ f ≫ eqToHom q' =
      eqToHom a ≫ (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom b := by
  cases a
  cases p
  cases q
  cases b
  simp

/-- Compose two morphism equalities conjugated by endpoint transports,
cancelling the shared middle transports. -/
theorem eqToHom_conj_comp {C : Type u} [Category.{v} C] {X X' Y Y' Z Z' : C}
    (p : X = X') (q : Y = Y') (r : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : f = eqToHom p ≫ f' ≫ eqToHom q.symm)
    (hg : g = eqToHom q ≫ g' ≫ eqToHom r.symm) :
    f ≫ g = eqToHom p ≫ (f' ≫ g') ≫ eqToHom r.symm := by
  subst p
  subst q
  subst r
  simp [hf, hg]

/-- Conjugate a square of isomorphisms.

If `u ≫ h₁.hom = h₂.hom ≫ v` then `h₂.inv ≫ u = v ≫ h₁.inv`.
Used when `StrongTrans.co` flips the direction of naturality isos. -/
theorem Iso.conj_sq {C : Type*} [Category C] {W X Y Z : C} (h₁ : X ≅ Y) (h₂ : W ≅ Z)
    (u : W ⟶ X) (v : Z ⟶ Y) (H : u ≫ h₁.hom = h₂.hom ≫ v) :
    h₂.inv ≫ u = v ≫ h₁.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← H, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A contravariant functor carries a commuting square with vertical
isomorphisms to the corresponding square for the inverse mapped isomorphisms. -/
@[reassoc]
theorem Functor.map_comp_mapIso_symm_hom_of_comm
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : CategoryTheory.Functor (Opposite C) D)
    {X₁ Y₁ X₂ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : f ≫ e₂.hom = e₁.hom ≫ g) :
    F.map f.op ≫ (F.mapIso e₁.op).symm.hom =
      (F.mapIso e₂.op).symm.hom ≫ F.map g.op := by
  have hinv : e₁.inv ≫ f = g ≫ e₂.inv :=
    Iso.conj_sq e₂ e₁ f g h
  have hop : f.op ≫ e₁.inv.op = e₂.inv.op ≫ g.op := by
    exact congrArg Quiver.Hom.op hinv
  have hmap := congrArg F.map hop
  rw [F.map_comp, F.map_comp] at hmap
  simpa only [Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv] using hmap

/-- Transport a five-part categorical pasting with two non-structural cells.

The three surrounding factors are intended for source, middle, and target
coherences. All six boundaries are explicit, so callers can transport a
whole pasting without asserting equalities between intermediate cells. -/
theorem fullPasting₂_heq
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (h₃ : X₃ = Y₃) (h₄ : X₄ = Y₄) (h₅ : X₅ = Y₅)
    {c₀ : X₀ ⟶ X₁} {u₁ : X₁ ⟶ X₂} {c₁ : X₂ ⟶ X₃}
    {u₂ : X₃ ⟶ X₄} {c₂ : X₄ ⟶ X₅}
    {d₀ : Y₀ ⟶ Y₁} {v₁ : Y₁ ⟶ Y₂} {d₁ : Y₂ ⟶ Y₃}
    {v₂ : Y₃ ⟶ Y₄} {d₂ : Y₄ ⟶ Y₅}
    (hc₀ : HEq c₀ d₀) (hu₁ : HEq u₁ v₁) (hc₁ : HEq c₁ d₁)
    (hu₂ : HEq u₂ v₂) (hc₂ : HEq c₂ d₂) :
    HEq (c₀ ≫ u₁ ≫ c₁ ≫ u₂ ≫ c₂)
      (d₀ ≫ v₁ ≫ d₁ ≫ v₂ ≫ d₂) := by
  subst Y₀
  subst Y₁
  subst Y₂
  subst Y₃
  subst Y₄
  subst Y₅
  rw [eq_of_heq hc₀, eq_of_heq hu₁, eq_of_heq hc₁,
    eq_of_heq hu₂, eq_of_heq hc₂]

/-- Transport three already-grouped packets of a pasting.

This is the endpoint-safe companion to `fullPasting₂_heq`: a caller may group
each coherence with its adjacent non-structural cell, so no equality is needed
at the internal coherence/cell boundary. Only composition data is needed;
no identity or associativity law is assumed. -/
theorem groupedPasting₃_heq
    {C : Type u} [CategoryStruct.{v} C]
    {X₀ X₁ X₂ X₃ : C} {Y₀ Y₁ Y₂ Y₃ : C}
    (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁)
    (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    {p₀ : X₀ ⟶ X₁} {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃}
    {q₀ : Y₀ ⟶ Y₁} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}
    (hp₀ : HEq p₀ q₀) (hp₁ : HEq p₁ q₁) (hp₂ : HEq p₂ q₂) :
    HEq (p₀ ≫ p₁ ≫ p₂) (q₀ ≫ q₁ ≫ q₂) := by
  subst Y₀
  subst Y₁
  subst Y₂
  subst Y₃
  rw [eq_of_heq hp₀, eq_of_heq hp₁, eq_of_heq hp₂]

end CategoryTheory
