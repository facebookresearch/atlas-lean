/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.ArtinReesExtensions
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# The category of extensions of an object with a fixed image

Let `F` be an exact functor between abelian categories which satisfies
`IsArtinReesLocalization P Q F`, let `T` be an object of `P` and `v : F T ⟶ U` a monomorphism to an
object of `Q`. The objects of `P` containing `T`, with an identification of their image with `U`
which carries the image of the inclusion of `T` to `v`, form a cofiltered category, whose morphisms
are the monomorphisms compatible with the inclusions of `T` and with the identifications of the
images.
-/

@[expose] public noncomputable section

namespace MathlibExt.ArtinRees

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]

/-- An extension of `T` with image `U`: an object satisfying `P` with a monomorphism from `T` and an
isomorphism from its image under `F` to `U` which carries the image of the monomorphism to `v`. -/
structure ObjectExtension (P : ObjectProperty C) (F : C ⥤ D) {T : C} {U : D} (v : F.obj T ⟶ U) where
  /-- The extension. -/
  obj : C
  /-- The extension satisfies `P`. -/
  prop : P obj
  /-- The inclusion. -/
  inc : T ⟶ obj
  /-- The inclusion is a monomorphism. -/
  mono_inc : Mono inc
  /-- The identification of the image. -/
  iso : F.obj obj ≅ U
  /-- The identification carries the image of the inclusion to `v`. -/
  fac : F.map inc ≫ iso.hom = v

namespace ObjectExtension

variable {P : ObjectProperty C} {F : C ⥤ D} {T : C} {U : D} {v : F.obj T ⟶ U}

/-- Morphisms of extensions are the monomorphisms compatible with all data. -/
@[ext] structure Hom (A B : ObjectExtension P F v) where
  /-- The underlying morphism. -/
  hom : A.obj ⟶ B.obj
  /-- The underlying morphism is a monomorphism. -/
  mono_hom : Mono hom
  /-- The underlying morphism is compatible with the inclusions of `T`. -/
  inc_hom : A.inc ≫ hom = B.inc
  /-- The underlying morphism is compatible with the identifications of the images. -/
  map_hom : F.map hom ≫ B.iso.hom = A.iso.hom

/-- The category of extensions of `T` with image `U`. Its morphisms are the monomorphisms compatible
with the inclusions of `T` and with the identifications of the images. -/
instance category : Category (ObjectExtension P F v) where
  Hom := Hom
  id A := ⟨𝟙 _, inferInstance, Category.comp_id _, by rw [F.map_id, Category.id_comp]⟩
  comp {A B B'} f g := ⟨f.hom ≫ g.hom, by have := f.mono_hom; have := g.mono_hom; infer_instance, by
    rw [← Category.assoc, f.inc_hom, g.inc_hom], by
    rw [F.map_comp, Category.assoc, g.map_hom, f.map_hom]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

omit [Abelian C] [Abelian D] in
/-- Two maps of extensions are equal if their underlying morphisms are equal. -/
lemma hom_ext {A B : ObjectExtension P F v} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := Hom.ext h

omit [Abelian C] [Abelian D] in
@[simp] private lemma comp_hom {A B B' : ObjectExtension P F v} (f : A ⟶ B) (g : B ⟶ B') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

omit [Abelian C] [Abelian D] in
@[simp] private lemma id_hom (A : ObjectExtension P F v) : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl

variable (P F v) in
/-- The functor sending an extension to its underlying object. -/
def forget : ObjectExtension P F v ⥤ C where
  obj A := A.obj
  map f := f.hom

omit [Abelian C] [Abelian D] in
/-- Two extensions are equal if their underlying objects are equal and their inclusions and
identifications agree along this equality. -/
lemma ext_of_eq {A B : ObjectExtension P F v} (h : A.obj = B.obj)
    (h₁ : A.inc ≫ eqToHom h = B.inc) (h₂ : F.map (eqToHom h) ≫ B.iso.hom = A.iso.hom) :
    A = B := by
  obtain ⟨X, hX, i, hi, e, he⟩ := A
  obtain ⟨Y, hY, i', hi', e', he'⟩ := B
  dsimp only at h
  subst h
  rw [eqToHom_refl, Category.comp_id] at h₁
  rw [eqToHom_refl, F.map_id, Category.id_comp] at h₂
  dsimp only at h₁ h₂
  subst h₁
  obtain rfl : e = e' := Iso.ext h₂.symm
  rfl

omit [Abelian C] [Abelian D] in
private lemma eqToHom_hom {A B : ObjectExtension P F v} (h : A = B) :
    (eqToHom h : A ⟶ B).hom = eqToHom (congrArg obj h) := by
  subst h; rfl

omit [Abelian C] [Abelian D] in
/-- Two functors to the category of extensions are equal if they agree on objects and the underlying
maps agree along the equalities of objects. -/
lemma functor_ext {𝓙 : Type*} [Category 𝓙] {A B : 𝓙 ⥤ ObjectExtension P F v}
    (h : ∀ j, A.obj j = B.obj j)
    (h' : ∀ {i j} (f : i ⟶ j), (A.map f).hom ≫ eqToHom (congrArg obj (h j)) =
      eqToHom (congrArg obj (h i)) ≫ (B.map f).hom) : A = B := by
  refine CategoryTheory.Functor.ext h fun i j f => hom_ext ?_
  rw [comp_hom, comp_hom, eqToHom_hom, eqToHom_hom, ← Category.assoc, ← h', Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {Q : ObjectProperty D}

/-- **The extensions form a cofiltered category.** Let `F` be an exact functor satisfying
`IsArtinReesLocalization P Q F`, let `T` be an object of `P` and `v : F T ⟶ U` a monomorphism to an
object of `Q`. The category of extensions of `T` with image `U` is cofiltered. -/
theorem isCofiltered (h : IsArtinReesLocalization P Q F) (hT : P T) (hU : Q U) [Mono v] :
    IsCofiltered (ObjectExtension P F v) where
  cone_objs A B := by
    have := A.mono_inc
    have := B.mono_inc
    obtain ⟨W, k, a, a', hW, ha, ha', hk, hk', hi, hφ⟩ :=
      h.exists_common_extension hT A.prop B.prop A.inc B.inc (A.iso ≪≫ B.iso.symm) (by
        rw [Iso.trans_hom, ← Category.assoc, A.fac, Iso.symm_hom, Iso.comp_inv_eq, B.fac])
    have hm : Mono k := by
      have : Mono (k ≫ a) := by rw [hk]; infer_instance
      exact mono_of_mono k a
    let E : ObjectExtension P F v :=
      { obj := W
        prop := hW
        inc := k
        mono_inc := hm
        iso := asIso (F.map a) ≪≫ A.iso
        fac := by
          rw [Iso.trans_hom, asIso_hom, ← Category.assoc, ← F.map_comp, hk, A.fac] }
    refine ⟨E, ⟨a, ha, hk, rfl⟩, ⟨a', ha', hk', ?_⟩, trivial⟩
    change F.map a' ≫ B.iso.hom = F.map a ≫ A.iso.hom
    rw [hφ]
    simp
  cone_maps A B f g := by
    have hF : F.map f.hom = F.map g.hom := by
      rw [← cancel_mono B.iso.hom, f.map_hom, g.map_hom]
    obtain ⟨W, k, a, hW, ha, hk, hi, hfg⟩ := h.exists_equalizing_extension A.prop B.prop A.inc
      f.hom g.hom hF (by rw [f.inc_hom, g.inc_hom])
    have hm : Mono k := by
      have := A.mono_inc
      have : Mono (k ≫ a) := by rw [hk]; infer_instance
      exact mono_of_mono k a
    let E : ObjectExtension P F v :=
      { obj := W
        prop := hW
        inc := k
        mono_inc := hm
        iso := asIso (F.map a) ≪≫ A.iso
        fac := by
          rw [Iso.trans_hom, asIso_hom, ← Category.assoc, ← F.map_comp, hk, A.fac] }
    exact ⟨E, ⟨a, ha, hk, rfl⟩, hom_ext hfg⟩
  nonempty := by
    obtain ⟨A, i, e, hA, hi, he⟩ := h.exists_extension hT hU v
    exact ⟨⟨A, hA, i, hi, e, he⟩⟩

end ObjectExtension

end MathlibExt.ArtinRees
