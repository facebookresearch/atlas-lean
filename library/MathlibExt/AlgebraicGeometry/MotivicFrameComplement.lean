/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Restricting a bundle frame to the complement of zero

On a test scheme where the affine frame map factors through the origin, all coordinates of
its pulled-back universal section vanish. The free coordinate projections detect zero, so the
classifying map factors through the bundle zero section. Applied on the fibre product with the
origin, this gives the range inclusion needed to lift through the affine open immersion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open GeneralModuleTotalSpaces GenericSectionMaps

private abbrev valOne {X : Scheme.{0}} {M : X.Modules}
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ M) : Γ(M, ⊤) :=
  (s.val.app (op ⊤)).hom (1 : Γ(X, ⊤))

private theorem form_val {X : Scheme.{0}} {M : X.Modules}
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ M) : topSectionHom X M (valOne s) = s :=
  sectionHom_homSection (Over.mk X.toSpecΓ) M s

private theorem val_form {X : Scheme.{0}} {M : X.Modules} (s : Γ(M, ⊤)) :
    valOne (topSectionHom X M s) = s :=
  homSection_sectionHom (Over.mk X.toSpecΓ) M s

private theorem val_zero_iff {X : Scheme.{0}} {M : X.Modules}
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ M) : valOne s = 0 ↔ s = 0 := by
  constructor
  · intro h
    rw [← form_val s, ← form_val (0 : SheafOfModules.unit X.ringCatSheaf ⟶ M)]
    exact congrArg (topSectionHom X M) h
  · rintro rfl
    rfl

private theorem comp_pull_zero {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {L M : Z.Modules} (a : L ⟶ M) :
    (Scheme.Modules.pullback (f ≫ g)).map a = 0 ↔
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) = 0 := by
  let e := Scheme.Modules.pullbackComp f g
  have h := e.hom.naturality a
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫ _ = _ at h
  constructor
  · intro hz
    exact zero_of_comp_mono (e.hom.app M) (by rw [h, hz, comp_zero])
  · intro hz
    exact zero_of_epi_comp (e.hom.app L) (by rw [← h, hz, zero_comp])

private abbrev transportedForm {X T V : Scheme.{0}} (M : X.Modules) (p : V ⟶ X)
    (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) (f : T ⟶ X) (g : T ⟶ V)
    (h : g ≫ p = f) :=
  LineBundleTaskContracts.pullbackSection g (topSectionHom V _ s) ≫
    (Scheme.Modules.pullbackComp g p).hom.app M ≫ (Scheme.Modules.pullbackCongr h).hom.app M

-- All maps around the pulled-back section are isomorphisms, even after another pullback.
private theorem map_transported_zero {X T V Z : Scheme.{0}} (F : T.Modules ⥤ Z.Modules)
    (M : X.Modules) (p : V ⟶ X) (s : Γ((Scheme.Modules.pullback p).obj M, ⊤))
    (f : T ⟶ X) (g : T ⟶ V) (h : g ≫ p = f) :
    F.map (transportedForm M p s f g h) = 0 ↔
      F.map ((Scheme.Modules.pullback g).map (topSectionHom V _ s)) = 0 := by
  simp only [transportedForm, LineBundleTaskContracts.pullbackSection, Functor.map_comp,
    Category.assoc, comp_eq_zero_iff_of_epi]
  rw [← Category.assoc, comp_eq_zero_iff_of_mono, comp_eq_zero_iff_of_mono]

private theorem pulled_zero {X T V : Scheme.{0}} (M : X.Modules) (p : V ⟶ X)
    (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) (f : T ⟶ X) (g : T ⟶ V)
    (h : g ≫ p = f) : pulledSection M p s f g h = 0 ↔
      (Scheme.Modules.pullback g).map (topSectionHom V _ s) = 0 :=
  (val_zero_iff (transportedForm M p s f g h)).trans
    (map_transported_zero (𝟭 T.Modules) M p s f g h)

-- The adjoint of the unit comparison acts on scalars by the scheme map itself.
private theorem scalar_pull_zero {X Y : Scheme.{0}} (f : X ⟶ Y)
    (s : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (h : f.appTop (valOne s) = 0) : (Scheme.Modules.pullback f).map s = 0 := by
  let e := AlgebraicBundleGeometry.pullbackUnit X Y f
  apply zero_of_comp_mono e.hom
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  let u := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have he : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom = u :=
    Equiv.apply_symm_apply _ _
  rw [he, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  exact (val_zero_iff (s ≫ u)).mp h

private theorem coord_total (X : Scheme.{0}) (d : ℕ) :
    ∑ i : Fin d, freeCoordinate X d i ≫ SheafOfModules.ιFree i = 𝟙 _ := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (Fin d))
  intro j
  have hj (i : Fin d) : SheafOfModules.ιFree j ≫ freeCoordinate X d i =
      if j = i then 𝟙 _ else 0 := by
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    simp [freeCoordinate]
  simp only [SheafOfModules.freeCofan_inj, Preadditive.comp_sum, ← Category.assoc, hj]
  calc
    _ = SheafOfModules.ιFree j := by simp [ite_comp]
    _ = _ := (Category.comp_id _).symm

private theorem detect_zero {X Y : Scheme.{0}} (F : X.Modules ⥤ Y.Modules) [F.Additive]
    {L : Y.Modules} {M : X.Modules} {d : ℕ}
    (φ : M ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin d)) (s : L ⟶ F.obj M)
    (h : ∀ i, s ≫ F.map (φ.hom ≫ freeCoordinate X d i) = 0) : s = 0 := by
  apply zero_of_comp_mono (F.map φ.hom)
  calc
    s ≫ F.map φ.hom = (s ≫ F.map φ.hom) ≫ F.map (𝟙 _) := by simp
    _ = 0 := by
      rw [← coord_total X d, F.map_sum, Preadditive.comp_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [Functor.map_comp, Category.assoc, ← Category.assoc (F.map φ.hom),
        ← Functor.map_comp, ← Category.assoc, h, zero_comp]

section

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)
  {X : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ} (G : BundleGeometry X M d)
  (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))

private theorem coordinates_at_origin {T : Scheme.{0}} (f : T ⟶ G.smoothTotal.scheme.left)
    (b : T ⟶ P.unit.scheme.left) (h : f ≫ frameSchemeMap A G φ = b ≫ (A.zero d).left)
    (i : Fin d) : f.appTop (frameCoordinate G φ i) = 0 := by
  let z := CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : Fin d ↦ 0))
  have hz : (A.zero d).left ≫ (A.affineIso d).hom = P.unitIso.hom ≫ Spec.map z :=
    (Iso.inv_comp_eq _).mp (A.zero_eq d)
  have eqn := congrArg (fun a ↦ a ≫ (A.affineIso d).hom) h
  simp only [frameSchemeMap, Category.assoc, Iso.inv_hom_id, Category.comp_id, hz] at eqn
  have hr := congrArg (fun a : T ⟶ Spec (.of (affineRing k d)) ↦
    (Scheme.ΓSpecIso _).inv ≫ a.appTop) eqn
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc,
    ← Scheme.ΓSpecIso_inv_naturality_assoc] at hr
  have hi := congrArg (fun a : CommRingCat.of (affineRing k d) ⟶ Γ(T, ⊤) ↦ a (MvPolynomial.X i)) hr
  change f.appTop ((framePolynomial G φ) (MvPolynomial.X i)) =
    b.appTop (P.unitIso.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv (z (MvPolynomial.X i)))) at hi
  simpa [framePolynomial, z] using hi

private theorem origin_factor {T : Scheme.{0}} (f : T ⟶ G.smoothTotal.scheme.left)
    (b : T ⟶ P.unit.scheme.left) (h : f ≫ frameSchemeMap A G φ = b ≫ (A.zero d).left) :
    f = (f ≫ G.projection.left) ≫ G.total.zero ≫ G.totalIso.inv := by
  let F := Scheme.Modules.pullback f
  let Q := Scheme.Modules.pullback G.projection.left
  let s := topSectionHom G.smoothTotal.scheme.left _ (smoothUniversal G)
  let e := AlgebraicBundleGeometry.pullbackUnit _ _ G.projection.left
  have hs : F.map s = 0 := by
    apply detect_zero (Q ⋙ F) φ (F.map s)
    intro i
    let c := φ.hom ≫ freeCoordinate X.scheme.left d i
    have hi : f.appTop (valOne (s ≫ Q.map c ≫ e.hom)) = 0 := by
      change f.appTop (((Q.map c ≫ e.hom).val.app (op ⊤)).hom (valOne s)) = 0
      rw [val_form]
      exact coordinates_at_origin A G φ f b h i
    have hh := scalar_pull_zero f _ hi
    apply zero_of_comp_mono (F.map e.hom)
    simpa only [c, Functor.map_comp, Functor.comp_map, Category.assoc] using hh
  let v := topSectionHom G.total.total _ G.total.universalSection
  have ht : (Scheme.Modules.pullback (f ≫ G.totalIso.hom)).map v = 0 := by
    apply (comp_pull_zero f G.totalIso.hom v).mpr
    apply (map_transported_zero F M _ G.total.universalSection
      G.projection.left G.totalIso.hom rfl).mp
    change F.map (topSectionHom _ _ (valOne (transportedForm M _ _ _ _ _))) = 0 at hs
    rwa [form_val] at hs
  let p := f ≫ G.projection.left
  have hz : (Scheme.Modules.pullback G.total.zero).map v = 0 :=
    (pulled_zero M _ _ _ _ (G.total.lift_over (𝟙 _) 0)).mp (G.total.lift_section (𝟙 _) 0)
  have hz' : (Scheme.Modules.pullback (p ≫ G.total.zero)).map v = 0 :=
    (comp_pull_zero p G.total.zero v).mpr (by rw [hz, Functor.map_zero])
  have eqn : f ≫ G.totalIso.hom = p ≫ G.total.zero :=
    (G.total.lift_unique p 0 _ (Category.assoc ..) ((pulled_zero M _ _ _ _ _).mpr ht)).trans
      (G.total.lift_unique p 0 _ (by simp) ((pulled_zero M _ _ _ _ _).mpr hz')).symm
  calc
    f = (f ≫ G.totalIso.hom) ≫ G.totalIso.inv := by simp
    _ = _ := by rw [eqn, Category.assoc]

private theorem complement_range :
    Set.range (G.complementInclusion.left ≫ frameSchemeMap A G φ) ⊆
      Set.range (A.complementInclusion d).left := by
  rw [A.complement_eq]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  let m := G.complementInclusion.left ≫ frameSchemeMap A G φ
  let q := pullback.fst m (A.zero d).left
  obtain ⟨t, hx, _⟩ := (Scheme.Pullback.Triplet.mk' (f := m) x y hy.symm).exists_preimage
  have eqn := origin_factor A G φ (q ≫ G.complementInclusion.left) (pullback.snd m (A.zero d).left)
    (by simpa only [Category.assoc] using pullback.condition (f := m) (g := (A.zero d).left))
  have h0 : G.complementInclusion.left x ∈ Set.range (G.total.zero ≫ G.totalIso.inv) := by
    refine ⟨((q ≫ G.complementInclusion.left) ≫ G.projection.left) t, ?_⟩
    have he := congrArg (fun a : pullback m (A.zero d).left ⟶ G.smoothTotal.scheme.left ↦ a t) eqn
    exact he.symm.trans (congrArg (fun z ↦ G.complementInclusion.left z) hx)
  exact (G.complement_eq ▸ (Set.mem_range_self x :
    G.complementInclusion.left x ∈ Set.range G.complementInclusion.left)) h0

end

/-- The computed frame map has its actual restriction to the nonzero complement. -/
public def native_frame_complement (k : Type) [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (P : SmoothProductSystem k) (A : StandardSchemes P)
    (X : SmoothScheme k) (M : X.scheme.left.Modules) (d : ℕ)
    (G : BundleGeometry X M d)
    (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d)) :
    FrameComplementMap A G φ := by
  letI := A.open_immersion d
  let m := G.complementInclusion.left ≫ frameSchemeMap A G φ
  let j := (A.complementInclusion d).left
  have h := IsOpenImmersion.lift_fac j m (complement_range A G φ)
  refine ⟨Over.homMk (IsOpenImmersion.lift j m _) ?_, Over.OverMorphism.ext h.symm⟩
  rw [← Over.w (A.complementInclusion d), ← Category.assoc, h, Category.assoc,
    (nativeFrameOver A G φ).over, Over.w]

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
