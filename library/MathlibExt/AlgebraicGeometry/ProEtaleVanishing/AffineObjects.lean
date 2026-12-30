/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.FilteredColimit
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Affine objects of the pro-étale site and their cofiltered limits

Fibre products of affine objects of the pro-étale site are affine, and every small cofiltered
diagram of affine objects has an affine limit, which is also its limit in schemes.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- `Spec` of a ring map is weakly étale if and only if the algebra is weakly étale.
theorem weaklyEtale_SpecMap_iff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R S))) ↔ Algebra.WeaklyEtale R S := by
  have h1 : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) ↔ Module.Flat R S := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff
  have h2 : Flat (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R S)))) ↔
      (Algebra.TensorProduct.lmul' R (S := S)).Flat := by
    rw [diagonal_SpecMap, MorphismProperty.cancel_right_of_respectsIso @Flat, Flat.SpecMap_iff]
    rfl
  exact ⟨fun h ↦ ⟨h1.1 h.flat, h2.1 h.flat_diagonal⟩, fun h ↦ ⟨h1.2 h.flat, h2.2 h.flat_lmul'⟩⟩

-- A morphism of affine schemes is weakly étale if and only if the map on global sections is.
theorem weaklyEtale_appTop_iff {U V : Scheme.{u}} (hU : IsAffine U) (hV : IsAffine V)
    (f : U ⟶ V) :
    WeaklyEtale f ↔ @Algebra.WeaklyEtale Γ(V, ⊤) Γ(U, ⊤) _ _ f.appTop.hom.toAlgebra := by
  let _ := f.appTop.hom.toAlgebra
  rw [← weaklyEtale_SpecMap_iff]
  exact MorphismProperty.arrow_mk_iso_iff @WeaklyEtale (arrowIsoSpecΓOfIsAffine f)

variable {X : Scheme.{u}}

-- The underlying scheme of an object of the pro-étale site.
abbrev toScheme (X : Scheme.{u}) : X.ProEt ⥤ Scheme.{u} := ProEt.forget X ⋙ Over.forget X

instance weaklyEtale_left {U V : X.ProEt} (f : U ⟶ V) : WeaklyEtale ((toScheme X).map f) := by
  let v : (toScheme X).obj V ⟶ X := V.hom
  have hv : WeaklyEtale v := V.prop
  have h : (toScheme X).map f ≫ v = U.hom := Over.w ((ProEt.forget X).map f)
  have : WeaklyEtale ((toScheme X).map f ≫ v) := by
    rw [h]
    exact U.prop
  exact WeaklyEtale.of_comp _ v

-- A scheme weakly étale over an object of the pro-étale site, as an object.
noncomputable def overObj (V : X.ProEt) {Y : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) : X.ProEt :=
  have : WeaklyEtale (f ≫ (show (toScheme X).obj V ⟶ X from V.hom)) :=
    MorphismProperty.comp_mem _ _ _ hf V.prop
  ProEt.mk (f ≫ (show (toScheme X).obj V ⟶ X from V.hom))

-- The structure morphism of `overObj`.
noncomputable def overι (V : X.ProEt) {Y : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) : overObj V f hf ⟶ V :=
  MorphismProperty.Over.homMk f rfl trivial

theorem toScheme_overι (V : X.ProEt) {Y : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) : (toScheme X).map (overι V f hf) = f := rfl

-- A morphism over `V`, as a morphism of objects of the pro-étale site.
noncomputable def overMap (V : X.ProEt) {Y Z : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) (g : Z ⟶ (toScheme X).obj V) (hg : WeaklyEtale g) (a : Y ⟶ Z)
    (ha : a ≫ g = f) : overObj V f hf ⟶ overObj V g hg :=
  MorphismProperty.Over.homMk a (by
    change a ≫ g ≫ _ = f ≫ _
    rw [← Category.assoc, ha]) trivial

theorem toScheme_overMap (V : X.ProEt) {Y Z : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) (g : Z ⟶ (toScheme X).obj V) (hg : WeaklyEtale g) (a : Y ⟶ Z)
    (ha : a ≫ g = f) : (toScheme X).map (overMap V f hf g hg a ha) = a := rfl

-- Morphisms to an object lift through `overι` as soon as they do so in schemes.
noncomputable def overLift (V : X.ProEt) {Y : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) {U : X.ProEt} (g : U ⟶ V) (a : (toScheme X).obj U ⟶ Y)
    (ha : a ≫ f = (toScheme X).map g) : U ⟶ overObj V f hf :=
  MorphismProperty.Over.homMk a (by
    change a ≫ f ≫ _ = _
    rw [← Category.assoc, ha]
    exact Over.w ((ProEt.forget X).map g)) trivial

theorem overLift_ι (V : X.ProEt) {Y : Scheme.{u}} (f : Y ⟶ (toScheme X).obj V)
    (hf : WeaklyEtale f) {U : X.ProEt} (g : U ⟶ V) (a : (toScheme X).obj U ⟶ Y)
    (ha : a ≫ f = (toScheme X).map g) : overLift V f hf g a ha ≫ overι V f hf = g := by
  apply (toScheme X).map_injective
  rw [Functor.map_comp]
  exact ha

instance preservesLimitsOfShape_toScheme {J : Type} [SmallCategory J] [FinCategory J]
    [IsConnected J] : PreservesLimitsOfShape J (toScheme X) := by
  have h1 : PreservesLimitsOfShape J (ProEt.forget X) := inferInstance
  have h2 : PreservesLimitsOfShape J (Over.forget X) := inferInstance
  exact comp_preservesLimitsOfShape _ _

-- A finite connected limit of affine objects is affine.
theorem isAffine_of_isLimit_finite {J : Type} [SmallCategory J] [FinCategory J] [IsConnected J]
    {D : J ⥤ X.ProEt} (c : Cone D) (hc : IsLimit c) (hD : ∀ j, IsAffine (D.obj j).left) :
    IsAffine c.pt.left := by
  have : ∀ j, IsAffine ((D ⋙ toScheme X).obj j) := hD
  exact Scheme.isAffine_of_isLimit _ (isLimitOfPreserves (toScheme X) hc)

theorem isAffine_pullback {U V W : X.ProEt} (f : U ⟶ W) (g : V ⟶ W) (hU : IsAffine U.left)
    (hV : IsAffine V.left) (hW : IsAffine W.left) : IsAffine (pullback f g).left := by
  have : IsConnected WalkingCospan := inferInstance
  refine isAffine_of_isLimit_finite _ (limit.isLimit (cospan f g)) fun j ↦ ?_
  match j with
  | .one => exact hW
  | .left => exact hU
  | .right => exact hV

theorem isAffine_widePullback {ι : Type} [Finite ι] {T V : X.ProEt} (f : T ⟶ V)
    (hT : IsAffine T.left) (hV : IsAffine V.left) :
    IsAffine (widePullback V (fun _ : ι ↦ T) fun _ ↦ f).left := by
  classical
  have := Fintype.ofFinite ι
  refine isAffine_of_isLimit_finite _ (limit.isLimit (WidePullbackShape.wideCospan V _ _))
    fun j ↦ ?_
  match j with
  | none => exact hV
  | some i => exact hT

section Limits

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ X.ProEt)
  (hD : ∀ i, IsAffine (D.obj i).left)

include hD

omit hD in
-- A cone over a cofiltered diagram is a limit cone if it is one in schemes.
theorem nonempty_isLimit_of_toScheme {D : I ⥤ X.ProEt} (c : Cone D)
    (hc : IsLimit ((toScheme X).mapCone c)) : Nonempty (IsLimit c) := by
  have hconn : IsConnected I := IsCofiltered.isConnected I
  have h1 : ReflectsLimitsOfShape I (Over.forget X) := inferInstance
  have h2 : IsLimit ((ProEt.forget X).mapCone c) := isLimitOfReflects (Over.forget X) hc
  exact ⟨isLimitOfReflects (ProEt.forget X) h2⟩

omit [IsCofiltered I] in
theorem isAffineHom_map {i j : I} (f : i ⟶ j) : IsAffineHom ((D ⋙ toScheme X).map f) := by
  have : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  infer_instance

-- A cofiltered limit of affine objects of the pro-étale site, computed in schemes, is weakly étale
-- over the base.
theorem weaklyEtale_of_isLimit (c : Cone (D ⋙ toScheme X)) (hc : IsLimit c) (i : I) :
    WeaklyEtale (c.π.app i) := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  have hA' : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let D' : Over i ⥤ Scheme.{u} := Over.forget i ⋙ D ⋙ toScheme X
  let c' : Cone D' := c.whisker (Over.forget i)
  have hc' : IsLimit c' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have hA'' : ∀ j, IsAffine (D'.obj j) := fun j ↦ hA j.left
  have hAf : ∀ {j k : Over i} (f : j ⟶ k), IsAffineHom (D'.map f) := fun f ↦ inferInstance
  obtain ⟨hcol⟩ := nonempty_isColimit_Γ_mapCocone D' c' hc'
  have key := weaklyEtale_colimit (R := Γ((D ⋙ toScheme X).obj i, ⊤)) hcol
    (fun j ↦ ((D ⋙ toScheme X).map j.unop.hom).appTop.hom) (c.π.app i).appTop.hom
    (fun j ↦ ?_) (fun j k f ↦ ?_) (fun j ↦ ?_)
  · exact (weaklyEtale_appTop_iff hA' (hA i) (c.π.app i)).2 key
  · have h1 := c.w j.unop.hom
    have h2 := congrArg (fun t : c.pt ⟶ (D ⋙ toScheme X).obj i ↦ t.appTop.hom) h1
    refine Eq.trans ?_ h2
    change _ = (c.π.app j.unop.left ≫ (D ⋙ toScheme X).map j.unop.hom).appTop.hom
    rw [Scheme.Hom.comp_appTop]
    rfl
  · have h1 : WeaklyEtale (D'.map f.unop) := inferInstanceAs
      (WeaklyEtale ((toScheme X).map (D.map f.unop.left)))
    have h2 := (weaklyEtale_appTop_iff (hA'' _) (hA'' _) (D'.map f.unop)).1 h1
    exact h2.flat
  · exact (weaklyEtale_appTop_iff (hA'' j.unop) (hA i) _).1
      (inferInstanceAs (WeaklyEtale ((toScheme X).map (D.map j.unop.hom))))

-- A small cofiltered diagram of affine objects has a limit in the pro-étale site, which is affine
-- and is also the limit in schemes.
theorem exists_isLimit : ∃ c : Cone D, Nonempty (IsLimit c) ∧
    Nonempty (IsLimit ((toScheme X).mapCone c)) ∧ IsAffine c.pt.left := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  have hconn : IsConnected I := IsCofiltered.isConnected I
  -- the limit in schemes
  have hlim : HasLimit (D ⋙ toScheme X) := by
    let α : D ⋙ toScheme X ⟶ ((D ⋙ toScheme X) ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
      (D ⋙ toScheme X).whiskerLeft ΓSpec.adjunction.unit
    have (i : _) : IsIso (α.app i) := IsAffine.affine
    have : IsIso α := NatIso.isIso_of_isIso_app α
    have : HasLimitsOfShape I CommRingCat.{u}ᵒᵖ := hasLimitsOfShape_op_of_hasColimitsOfShape
    exact hasLimit_of_iso (asIso α).symm
  let c₀ := limit.cone (D ⋙ toScheme X)
  have hc₀ : IsLimit c₀ := limit.isLimit _
  have i₀ : I := (IsCofiltered.nonempty (C := I)).some
  let p : ∀ i, c₀.pt ⟶ X := fun i ↦ c₀.π.app i ≫ (D.obj i).hom
  have hp : ∀ {i j : I} (f : i ⟶ j), p i = p j := fun {i j} f ↦ by
    have h1 : (toScheme X).map (D.map f) ≫ (D.obj j).hom = (D.obj i).hom :=
      Over.w ((ProEt.forget X).map (D.map f))
    simp only [p]
    rw [← h1, ← c₀.w f, Category.assoc]
    rfl
  have hp' : ∀ i, p i = p i₀ := fun i ↦
    constant_of_preserves_morphisms p (fun _ _ f ↦ hp f) i i₀
  have hwe : WeaklyEtale (p i₀) := by
    have h1 := weaklyEtale_of_isLimit D hD c₀ hc₀ i₀
    have h2 : WeaklyEtale (D.obj i₀).hom := (D.obj i₀).prop
    exact MorphismProperty.comp_mem _ _ _ h1 h2
  let c : Cone D :=
    { pt := ProEt.mk (p i₀)
      π :=
        { app := fun i ↦ MorphismProperty.Over.homMk (c₀.π.app i) (hp' i) trivial
          naturality := fun i j f ↦ by
            apply (toScheme X).map_injective
            exact c₀.π.naturality f } }
  have hc : IsLimit ((toScheme X).mapCone c) := hc₀
  exact ⟨c, nonempty_isLimit_of_toScheme c hc, ⟨hc⟩, Scheme.isAffine_of_isLimit c₀ hc₀⟩

-- Limits of small cofiltered diagrams of affine objects are limits in schemes.
theorem nonempty_isLimit_mapCone {c : Cone D} (hc : IsLimit c) :
    Nonempty (IsLimit ((toScheme X).mapCone c)) := by
  obtain ⟨c', ⟨h1⟩, ⟨h2⟩, -⟩ := exists_isLimit D hD
  exact ⟨h2.ofIsoLimit ((Cone.functoriality D (toScheme X)).mapIso (h1.uniqueUpToIso hc))⟩

theorem isAffine_of_isLimit_cofiltered {c : Cone D} (hc : IsLimit c) : IsAffine c.pt.left := by
  have : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  exact Scheme.isAffine_of_isLimit _ (nonempty_isLimit_mapCone D hD hc).some

omit hD [IsCofiltered I] in
-- Flat morphisms of affine schemes lift generalizations.
theorem generalizingMap_of_flat {U V : Scheme.{u}} (hU : IsAffine U) (hV : IsAffine V) (f : U ⟶ V)
    [Flat f] : GeneralizingMap f := by
  have h1 : Flat (Spec.map f.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff @Flat (arrowIsoSpecΓOfIsAffine f)).1 inferInstance
  have h2 : GeneralizingMap (Spec.map f.appTop) :=
    RingHom.Flat.generalizingMap_comap (Flat.SpecMap_iff.1 h1)
  exact (MorphismProperty.arrow_mk_iso_iff (topologically GeneralizingMap)
    (arrowIsoSpecΓOfIsAffine f)).2 h2

-- If the transition maps of a small cofiltered diagram of affine objects are surjective, so are the
-- projections of its limit.
theorem surjective_π {c : Cone D} (hc : IsLimit c)
    (hs : ∀ ⦃i j : I⦄ (f : i ⟶ j), Function.Surjective ((toScheme X).map (D.map f))) (i : I) :
    Function.Surjective ((toScheme X).map (c.π.app i)) := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  have hA' : IsAffine ((toScheme X).obj c.pt) := isAffine_of_isLimit_cofiltered D hD hc
  obtain ⟨hc'⟩ := nonempty_isLimit_mapCone D hD hc
  have hgen := generalizingMap_of_flat hA' (hA i) ((toScheme X).map (c.π.app i))
  intro v
  -- the image meets the closure of `v`
  let U : ((D ⋙ toScheme X).obj i).Opens := ⟨(closure {v})ᶜ, isClosed_closure.isOpen_compl⟩
  have hU : ¬ ((toScheme X).map (c.π.app i)) ⁻¹ᵁ U = ⊤ := by
    intro h
    obtain ⟨j, f, hj⟩ := exists_map_eq_top (D ⋙ toScheme X) _ hc' U h
    obtain ⟨w, hw⟩ := hs f v
    have h1 : w ∈ (D ⋙ toScheme X).map f ⁻¹ᵁ U := by
      rw [hj]
      trivial
    exact h1 (by
      change (toScheme X).map (D.map f) w ∈ closure {v}
      rw [hw]
      exact subset_closure rfl)
  obtain ⟨x, hx⟩ : ∃ x : (toScheme X).obj c.pt, ((toScheme X).map (c.π.app i)) x ∈ closure {v} := by
    by_contra! h
    exact hU (top_le_iff.1 fun x _ ↦ h x)
  obtain ⟨y, -, hy⟩ := hgen (specializes_iff_mem_closure.2 hx)
  exact ⟨y, hy⟩

end Limits

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
