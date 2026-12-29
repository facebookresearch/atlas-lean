/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.IsFinite
public import MathlibExt.CategoryTheory.Waldhausen.Basic

import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The Waldhausen structure on finite abelian groups without gluing

Cofibrations are monomorphisms, and weak equivalences are isomorphisms.
The ambient pushout is finite because it is a quotient of a finite binary
biproduct. An intrinsic monomorphism is ambient monic because its ambient
kernel is finite and so can be used to test cancellation in the full
subcategory.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

universe u

namespace AddCommGrpCat

private abbrev FinAb := ObjectProperty.FullSubcategory AddCommGrpCat.isFinite.{u}

local notation "Pfin" => AddCommGrpCat.isFinite

private theorem ambientMono {X Y : FinAb.{u}} (f : X ⟶ Y) [Mono f] : Mono f.hom := by
  let K : FinAb.{u} :=
    ⟨kernel f.hom, (Pfin).prop_of_mono (kernel.ι f.hom) X.property⟩
  let k : K ⟶ X := ObjectProperty.homMk (kernel.ι f.hom)
  let z : K ⟶ X := ObjectProperty.homMk (0 : K.obj ⟶ X.obj)
  have h : k ≫ f = z ≫ f := by
    apply ObjectProperty.hom_ext
    change kernel.ι f.hom ≫ f.hom = (0 : kernel f.hom ⟶ X.obj) ≫ f.hom
    rw [kernel.condition, zero_comp]
  have hk : kernel.ι f.hom = 0 :=
    congrArg (fun t : K ⟶ X => t.hom) ((cancel_mono f).mp h)
  exact Abelian.mono_of_kernel_ι_eq_zero f.hom hk

/-- Finite abelian groups have cofibrations given by monomorphisms and weak equivalences
by isomorphisms. Cobase change uses the ambient pushout with its finite apex. -/
noncomputable instance instFiniteWaldhausenCategoryWithoutGluing :
    WaldhausenCategoryWithoutGluing
      (ObjectProperty.FullSubcategory AddCommGrpCat.isFinite.{u}) where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration := by
    intro X f
    exact ⟨fun g h _ => (isZero_zero FinAb.{u}).eq_of_tgt g h⟩
  cofibration_pushout := by
    intro X Y i hi X' f
    have : Mono i := hi
    let a : X.obj ⟶ X'.obj := f.hom
    let b : X.obj ⟶ Y.obj := i.hom
    have : Mono b := ambientMono i
    let q := Abelian.BiproductToPushoutIsCokernel.biproductToPushout a b
    have : Epi q := Cofork.IsColimit.epi
      (Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout a b)
    have hP : Pfin (pushout a b) :=
      (Pfin).prop_of_epi q ((Pfin).prop_biprod X'.property Y.property)
    let Q : FinAb.{u} := ⟨pushout a b, hP⟩
    let l : X' ⟶ Q := ObjectProperty.homMk (pushout.inl a b)
    let r : Y ⟶ Q := ObjectProperty.homMk (pushout.inr a b)
    have hs : IsPushout a b (pushout.inl a b) (pushout.inr a b) :=
      IsPushout.of_hasPushout a b
    let e : span f i ⋙ (Pfin).ι ≅ span a b := spanCompIso (Pfin).ι f i
    let c : Cocone (span f i ⋙ (Pfin).ι) :=
      (Cocone.precompose e.hom).obj hs.cocone
    have hc : IsColimit c :=
      (IsColimit.precomposeHomEquiv e hs.cocone).symm hs.isColimit
    have hcP : Pfin c.pt := by
      change Pfin (pushout a b)
      exact hP
    have : CreatesColimit (span f i) (Pfin).ι :=
      createsColimitFullSubcategoryInclusion' (span f i) hc hcP
    have hmapped : IsPushout ((Pfin).ι.map f) ((Pfin).ι.map i)
        ((Pfin).ι.map l) ((Pfin).ι.map r) := by
      change IsPushout a b (pushout.inl a b) (pushout.inr a b)
      exact hs
    have hl : Mono (pushout.inl a b) := Abelian.mono_pushout_of_mono_g a b
    refine ⟨Q, l, r, IsPushout.of_map_of_faithful (Pfin).ι hmapped, ?_⟩
    exact (Pfin).ι.mono_of_mono_map (f := l) hl

end AddCommGrpCat
