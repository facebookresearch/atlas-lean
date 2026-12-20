/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Homology detects a map from a single object to a lower-bounded target

Upper truncation factors a map from a degree-n single object through the
pure degree-n part of a target concentrated in degrees at least n. The
native single functor is full, and its normalized homology functor is the
identity. This detects the original maps, without choosing model agreement.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace DerivedCategory.Plus

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private lemma betweenSingles_hom_ext_of_homologyMap
    (n : ℤ) {M N : C}
    {f g : (singleFunctor C n).obj M ⟶ (singleFunctor C n).obj N}
    (h : (homologyFunctor C n).map f = (homologyFunctor C n).map g) : f = g := by
  let S := singleFunctor C n
  let H := homologyFunctor C n
  let η := singleFunctorCompHomologyFunctorIso (C := C) n
  let a := S.preimage f
  let b := S.preimage g
  have hab : H.map (S.map a) = H.map (S.map b) := by
    rw [S.map_preimage, S.map_preimage]
    exact h
  have hcoef : a = b := by
    apply (cancel_epi (η.hom.app M)).1
    rw [← η.hom.naturality a, ← η.hom.naturality b, hab]
  calc
    f = S.map a := (S.map_preimage f).symm
    _ = S.map b := by rw [hcoef]
    _ = g := S.map_preimage g

/-- Degree-n homology detects maps from a single object into the actual lower range. -/
lemma fromSingle_hom_ext_of_homologyMap
    (n : ℤ) {M : C} {Y : Plus C} [Y.IsGE n]
    {f g : (singleFunctor C n).obj M ⟶ Y}
    (h : (homologyFunctor C n).map f = (homologyFunctor C n).map g) : f = g := by
  let t := TStructure.t (C := C)
  let L := (t.truncLT (n + 1)).obj Y
  let u := (t.truncLTι (n + 1)).app Y
  let f' := t.liftTruncLT f n (n + 1) rfl
  let g' := t.liftTruncLT g n (n + 1) rfl
  let H := homologyFunctor C n
  letI : IsIso (H.map u) := isIso_homologyMap_truncLTι_app (n + 1) n (by omega) Y
  have hh : H.map f' = H.map g' := by
    apply (cancel_mono (H.map u)).1
    rw [← H.map_comp, ← H.map_comp, t.liftTruncLT_ι, t.liftTruncLT_ι, h]
  letI : L.IsGE n := by
    rw [← isGE_ι_obj_iff, DerivedCategory.isGE_iff]
    intro i hi
    exact (isZero_homology_of_isGE Y n i hi).of_iso
      ((truncLTCompHomologyFunctorIso (C := C) (n + 1) i (by omega)).app Y)
  letI : L.IsLE n := by
    have hL : t.IsLE L (n + 1 - 1) := by infer_instance
    simpa using hL
  obtain ⟨N, ⟨eD⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (ι.obj L) n
  let e : L ≅ (singleFunctor C n).obj N := ι.preimageIso eD
  have he : f' ≫ e.hom = g' ≫ e.hom :=
    betweenSingles_hom_ext_of_homologyMap n (by rw [H.map_comp, H.map_comp, hh])
  have hfg : f' = g' := (cancel_mono e.hom).1 he
  calc
    f = f' ≫ u := (t.liftTruncLT_ι f n (n + 1) rfl).symm
    _ = g' ≫ u := by rw [hfg]
    _ = g := t.liftTruncLT_ι g n (n + 1) rfl

end DerivedCategory.Plus
