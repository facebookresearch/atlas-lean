/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteBundleCycleRealization
import MathlibExt.AlgebraicGeometry.MotivicFrameComplement
import MathlibExt.AlgebraicGeometry.FiniteTransferOpenTarget
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Vanishing of the finite bundle section on the complement

Over a nonzero vector of the auxiliary bundle, the sum vector has nonzero second
coordinate. The frame therefore puts the restricted correspondence in punctured affine
space. The affine cokernel kills that correspondence before tensoring with coefficients.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicAffineQuotientModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicBundleModels GeneralModuleTotalSpaces GenericSectionMaps
open PointedMotivicModels PointedMotivicQuotients GeneralMotivicBundleFrameMaps
open FiniteBundleCycleRealization

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

section Coefficient

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {A : StandardSchemes P}
  {R : RepresentableSystem D G}
  (N : NisTensorSystem k)

private theorem tensor_restrict_zero (F H : NisModules (k := k)) {U V : (SmoothScheme k)ᵒᵖ}
    (f : U ⟶ V) (x : F.obj.obj U) (y : H.obj.obj U) (h : F.obj.map f x = 0) :
    ((N.functor.obj F).obj H).obj.map f (tensorElement N F H U x y) = 0 := by
  let η := (sheafificationAdjunction (nisnevichTopology (k := k))
    (ModuleCat.{1} ℤ)).unit.app (N.presheaf F H)
  have ht := N.presheaf_action F H U V f x y
  rw [h, TensorProduct.zero_tmul] at ht
  have hz : (N.presheaf F H).map f ((N.termIso F H U).inv (TensorProduct.tmul ℤ x y)) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (N.termIso F H V).hom).injective
    simpa only [map_zero] using ht
  unfold tensorElement
  refine ((N.objectIso F H).inv.hom.naturality_apply f _).symm.trans ?_
  refine (congrArg ((N.objectIso F H).inv.hom.app V) (η.naturality_apply f _).symm).trans ?_
  change (N.objectIso F H).inv.hom.app V (η.app V ((N.presheaf F H).map f _)) = 0
  rw [hz, map_zero, map_zero]

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
private theorem quotient_zero (U V X Y : CorrespondenceObject D G) (i : V ⟶ U) (j : X ⟶ Y)
    (a : Cycles U.scheme Y.scheme) (b : Cycles V.scheme X.scheme)
    (h : composeCycles D (show Cycles V.scheme U.scheme from i) a =
      composeCycles D b (show Cycles X.scheme Y.scheme from j)) :
    (cokernel (R.functor.map j).hom).map i.op
      ((cokernel.π (R.functor.map j).hom).app (op U)
        ((eqToHom (R.object_eq Y)).hom.app (op U)
          (((R.model Y).valueIso U).inv (ULift.up a)))) = 0 := by
  have e := ((R.model Y).action_eq U V i a).trans (h ▸ (R.target_eq X Y V j b).symm)
  have he := (ConcreteCategory.bijective_of_isIso ((R.model Y).valueIso V).hom).injective e
  rw [← (cokernel.π (R.functor.map j).hom).naturality_apply,
    ← (eqToHom (R.object_eq Y)).hom.naturality_apply, he]
  let r := eqToHom (R.object_eq X) ≫ R.functor.map j ≫ eqToHom (R.object_eq Y).symm
  have hr : r ≫ eqToHom (R.object_eq Y) = eqToHom (R.object_eq X) ≫ R.functor.map j := by
    simp [r]
  have hc : r.hom ≫ (eqToHom (R.object_eq Y)).hom ≫ cokernel.π (R.functor.map j).hom = 0 := by
    rw [← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, hr,
      ObjectProperty.FullSubcategory.comp_hom, Category.assoc, cokernel.condition, comp_zero]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (op V)) hc)
    (((R.model X).valueIso V).inv (ULift.up b))

private theorem affineCoefficientClass_restrict_zero {U V : SmoothScheme k} (f : V ⟶ U)
    (n : ℕ) (A₁ : ModuleCat.{1} ℤ) (z : Cycles U (A.affine n)) (v : A₁)
    (h : ∃ b : Cycles V (A.complement n), composeCycles D (graphCycle G f) z =
      composeCycles D b (graphCycle G (A.complementInclusion n))) :
    (affineCoefficient (D := D) (G := G) (A := A) (R := R) N n A₁).obj.map f.op
      (affineCoefficientClass (D := D) (G := G) (A := A) (R := R) N n A₁ U z v) = 0 := by
  obtain ⟨b, hb⟩ := h
  apply tensor_restrict_zero
  let η := (sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.app
    (graphRestriction D G (affineQuotientPresheaf D G P A R n))
  unfold affineCycleClass affineQuotientSheaf
  refine (η.naturality_apply f.op _).symm.trans ?_
  exact (congrArg (η.app (op V)) (quotient_zero (R := R) ⟨U⟩ ⟨V⟩ ⟨A.complement n⟩ ⟨A.affine n⟩
    (graphCycle G f) (graphCycle G (A.complementInclusion n)) z b hb)).trans
      (map_zero (η.app (op V)).hom)

end Coefficient

section Zero

variable {X Y Z : Scheme.{0}} {M : X.Modules}

-- Vanishing is unaffected by the isomorphisms comparing successive pullbacks.
private theorem pulled_form_zero (V : TotalSpace X M) (f : Z ⟶ X) (g : Z ⟶ V.total)
    (h : g ≫ V.projection = f) (a : Y ⟶ Z) :
    (Scheme.Modules.pullback a).map (topSectionHom Z _
      (pulledSection M V.projection V.universalSection f g h)) = 0 ↔
    (Scheme.Modules.pullback (a ≫ g)).map (topSectionHom V.total _ V.universalSection) = 0 := by
  let t := LineBundleTaskContracts.pullbackSection g (topSectionHom V.total _ V.universalSection) ≫
    (Scheme.Modules.pullbackComp g V.projection).hom.app M ≫
      (Scheme.Modules.pullbackCongr h).hom.app M
  have ht : topSectionHom Z _ (pulledSection M V.projection V.universalSection f g h) = t :=
    sectionHom_homSection (Over.mk Z.toSpecΓ) _ t
  let e := Scheme.Modules.pullbackComp a g
  rw [ht, ← comp_eq_zero_iff_of_epi (e.hom.app (SheafOfModules.unit V.total.ringCatSheaf)),
    ← e.hom.naturality, comp_eq_zero_iff_of_mono]
  simp only [t, LineBundleTaskContracts.pullbackSection, Functor.map_comp, Functor.comp_map,
    Category.assoc, comp_eq_zero_iff_of_epi]
  rw [← Category.assoc, comp_eq_zero_iff_of_mono, comp_eq_zero_iff_of_mono]

private theorem zero_vanishes (V : TotalSpace X M) (a : Y ⟶ X) :
    (Scheme.Modules.pullback (a ≫ V.zero)).map
      (topSectionHom V.total _ V.universalSection) = 0 := by
  apply (pulled_form_zero V (𝟙 X) V.zero V.zero_projection a).mp
  change (Scheme.Modules.pullback a).map (topSectionHom X _
    (pulledSection M V.projection V.universalSection _ (V.lift (𝟙 X) 0) _)) = 0
  have h : topSectionHom X ((Scheme.Modules.pullback (𝟙 X)).obj M) 0 = 0 :=
    sectionHom_homSection (Over.mk X.toSpecΓ) _ 0
  rw [V.lift_section, h, Functor.map_zero]

private theorem zero_factor (V : TotalSpace X M) (g : Z ⟶ V.total)
    (hg : (Scheme.Modules.pullback g).map (topSectionHom V.total _ V.universalSection) = 0) :
    g = (g ≫ V.projection) ≫ V.zero := by
  let f := g ≫ V.projection
  have aux (b : Z ⟶ V.total) (hb : b ≫ V.projection = f)
      (hz : (Scheme.Modules.pullback b).map (topSectionHom V.total _ V.universalSection) = 0) :
      b = V.lift f 0 := by
    apply V.lift_unique f 0 b hb
    simp only [pulledSection, LineBundleTaskContracts.pullbackSection, hz, comp_zero, zero_comp]
    rfl
  exact (aux g rfl hg).trans (aux (f ≫ V.zero) (by simp) (zero_vanishes V f)).symm

end Zero

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} (N : NisTensorSystem k)

section Bundle

variable {X : SmoothScheme k} {M L : X.scheme.left.Modules} {d e n : ℕ}
  (G₁ : BundleGeometry X M d) (G₂ : BundleGeometry X L e) (S : BundleGeometry X (M ⊞ L) n)
  (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin n))
  (z : G₁.RelativeGenerator)

private theorem section_snd :
    topSectionHom _ _ (sumSection G₁ G₂ z) ≫
        (Scheme.Modules.pullback (cycleBase G₁ G₂ z)).map biprod.snd =
      topSectionHom _ _ (lSection G₁ G₂ z) := by
  let F := Scheme.Modules.pullback (cycleBase G₁ G₂ z)
  let Z := cycleScheme G₁ G₂ z
  let B := Over.mk Z.toSpecΓ
  have h : ((F.map (biprod.snd : M ⊞ L ⟶ L)).val.app (op ⊤)).hom (sumSection G₁ G₂ z) =
      lSection G₁ G₂ z := by
    have hl : F.map biprod.inl ≫ F.map (biprod.snd : M ⊞ L ⟶ L) = 0 := by
      rw [← F.map_comp, biprod.inl_snd, F.map_zero]
    have hr : F.map biprod.inr ≫ F.map (biprod.snd : M ⊞ L ⟶ L) = 𝟙 _ := by
      rw [← F.map_comp, biprod.inr_snd, F.map_id]
    unfold sumSection
    rw [map_add]
    change ((F.map biprod.inl ≫ F.map (biprod.snd : M ⊞ L ⟶ L)).val.app (op ⊤)).hom
        (eSection G₁ G₂ z) + ((F.map biprod.inr ≫ F.map (biprod.snd : M ⊞ L ⟶ L)).val.app
          (op ⊤)).hom (lSection G₁ G₂ z) = _
    rw [hl, hr]
    exact zero_add _
  let t := topSectionHom Z _ (sumSection G₁ G₂ z) ≫ F.map (biprod.snd : M ⊞ L ⟶ L)
  refine (sectionHom_homSection B _ t).symm.trans (congrArg (topSectionHom Z _) ?_)
  change ((F.map (biprod.snd : M ⊞ L ⟶ L)).val.app (op ⊤)).hom
    (((topSectionHom Z _ (sumSection G₁ G₂ z)).val.app (op ⊤)).hom (1 : Γ(Z, ⊤))) = _
  have hv : ((topSectionHom Z _ (sumSection G₁ G₂ z)).val.app (op ⊤)).hom (1 : Γ(Z, ⊤)) =
      sumSection G₁ G₂ z := homSection_sectionHom B _ _
  rw [hv, h]

private abbrev sumLift := S.total.lift (cycleBase G₁ G₂ z) (sumSection G₁ G₂ z)

private theorem factor_second {T : Scheme.{0}} (a : T ⟶ cycleScheme G₁ G₂ z)
    (b : T ⟶ X.scheme.left) (h : a ≫ sumLift G₁ G₂ S z = b ≫ S.total.zero) :
    a ≫ lVector G₁ G₂ z = ((a ≫ lVector G₁ G₂ z) ≫ G₂.total.projection) ≫ G₂.total.zero := by
  have hs : (Scheme.Modules.pullback a).map (topSectionHom _ _ (sumSection G₁ G₂ z)) = 0 := by
    have hz := zero_vanishes S.total b
    rw [← h, ← pulled_form_zero S.total _ _ (S.total.lift_over _ _) a] at hz
    rw [S.total.lift_section] at hz
    exact hz
  apply zero_factor
  rw [← pulled_form_zero G₂.total _ _ (lVector_over G₁ G₂ z) a]
  change (Scheme.Modules.pullback a).map (topSectionHom _ _ (lSection G₁ G₂ z)) = 0
  rw [← section_snd, Functor.map_comp, hs, zero_comp]

-- Test the putative zero on the fiber product. The two original points need not
-- be rational over the ground field, or even have the same residue field.
private theorem sum_nonzero (t : cycleScheme G₁ G₂ z)
    (ht : pullback.snd (relativeBase G₁ z) G₂.projection.left t ∈
      Set.range G₂.complementInclusion.left) :
    (sumLift G₁ G₂ S z ≫ S.totalIso.inv) t ∈ Set.range S.complementInclusion.left := by
  rw [S.complement_eq]
  rintro ⟨x, hx⟩
  have he : sumLift G₁ G₂ S z t = S.total.zero x := S.totalIso.inv.homeomorph.injective hx.symm
  obtain ⟨u, hu, _⟩ := (Scheme.Pullback.Triplet.mk' (f := sumLift G₁ G₂ S z)
    (g := S.total.zero) t x he).exists_preimage
  let a := pullback.fst (sumLift G₁ G₂ S z) S.total.zero
  have hz := factor_second G₁ G₂ S z a (pullback.snd _ _) pullback.condition
  rw [G₂.complement_eq] at ht
  apply ht
  refine ⟨((a ≫ lVector G₁ G₂ z) ≫ G₂.total.projection) u, ?_⟩
  change (((a ≫ lVector G₁ G₂ z) ≫ G₂.total.projection) ≫ G₂.total.zero ≫ G₂.totalIso.inv) u = _
  rw [← Category.assoc, ← hz, Category.assoc, lVector, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Scheme.Hom.comp_apply, show a u = t from hu]
  rfl

private theorem affine_nonzero (t : cycleScheme G₁ G₂ z)
    (ht : pullback.snd (relativeBase G₁ z) G₂.projection.left t ∈
      Set.range G₂.complementInclusion.left) :
    affineVector A G₁ G₂ S φ z t ∈ Set.range (A.complementInclusion n).left := by
  obtain ⟨x, hx⟩ := sum_nonzero G₁ G₂ S z t ht
  let C := native_frame_complement k P A X (M ⊞ L) n S φ
  refine ⟨C.map.left x, ?_⟩
  have e := congrArg (fun f : S.complement ⟶ A.affine n ↦ f.left x) C.square.symm
  change (A.complementInclusion n).left (C.map.left x) =
    (frameMap A S φ (nativeFrameOver A S φ)).left (S.complementInclusion.left x) at e
  rw [hx] at e
  exact e

end Bundle

private theorem section_zero (Q : PointedSimplicialModuleFunctor k) (H : ModuleSectionSystem Q)
    {U V : SmoothScheme k} (f : U ⟶ V) (F : NisModules (k := k))
    (x : F.obj.obj (op V)) (h : F.obj.map f.op x = 0) :
    representedMap f ≫ H.sectionMap F V x =
      zeroMap (representedPointed U) (pointedConstantModule Q F) := by
  apply Under.UnderMorphism.ext
  refine NatTrans.ext (funext fun W ↦ ?_)
  cases W with | op W =>
  refine NatTrans.ext (funext fun n ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro y
  change Option (ULift.{1} (W ⟶ U)) at y
  cases y with
  | none =>
    exact congrArg (fun z ↦ (z.app (op W)).app n PUnit.unit) (Under.w (H.sectionMap F V x))
  | some g =>
    let E := (Functor.const SimplexCategoryᵒᵖ).obj F
    let i := ((Q.underlyingIso.app E).hom.app (op W)).app n
    apply (ConcreteCategory.bijective_of_isIso i).injective
    change i (((H.sectionMap F V x).right.app (op W)).app n (some (ULift.up (g.down ≫ f)))) = _
    dsimp only [i, E]
    rw [H.value, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, h, map_zero]
    exact (Q.zero_eq E (op W) n _).symm

variable (Q : PointedSimplicialModuleFunctor k)
  (Msec : ModuleSectionSystem Q)

/-- The actual finite-cycle coefficient section vanishes on the original nonzero complement. -/
public theorem native_finite_bundle_complement_null
    (X : SmoothScheme k) (M L : X.scheme.left.Modules) (d e n : ℕ)
    (G : BundleGeometry X M d) (G_L : BundleGeometry X L e)
    (G_S : BundleGeometry X (M ⊞ L) n)
    (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin n))
    (C_G : ∀ z : G.RelativeGenerator, CycleGeometry A G G_L G_S φ z)
    (A₁ : ModuleCat.{1} ℤ) (z : RelativeCoefficientCycles G A₁) :
    ComplementNull (D₀ := D₀) (G₀ := G₀) (R := R)
      A G G_L G_S φ N Q Msec C_G A₁ z := by
  constructor
  apply section_zero
  unfold coefficientClass Finsupp.sum
  rw [map_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  apply affineCoefficientClass_restrict_zero
  have := A.open_immersion n
  unfold CycleGeometry.cycle
  apply restrict_sum_factors_open
  intro w _ p hp hL
  change p ∈ (((C_G g).image w).support : Set (productScheme G_L.smoothTotal (A.affine n))) at hp
  rw [(C_G g).image_eq] at hp
  let π := cycleProjection A G G_L G_S φ g
  have : IsFinite π := (C_G g).finite
  have hs : closure {π w.2.1.genericPoint} ⊆ Set.range π :=
    closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
      π.isClosedMap.isClosed_range
  obtain ⟨t, rfl⟩ := hs hp
  have h₁ : π ≫ pullback.fst G_L.smoothTotal.scheme.hom (A.affine n).scheme.hom =
      pullback.snd (relativeBase G g) G_L.projection.left := pullback.lift_fst ..
  have h₂ : π ≫ pullback.snd G_L.smoothTotal.scheme.hom (A.affine n).scheme.hom =
      affineVector A G G_L G_S φ g := pullback.lift_snd ..
  change (π ≫ pullback.fst _ _) t ∈ Set.range G_L.complementInclusion.left at hL
  change (π ≫ pullback.snd _ _) t ∈ Set.range (A.complementInclusion n).left
  rw [h₁] at hL
  rw [h₂]
  exact affine_nonzero G G_L G_S φ g t hL

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
