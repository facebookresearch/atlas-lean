/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FinitePresentationCharts
public import MathlibExt.AlgebraicGeometry.PushforwardLocalizing

/-!
# Direct images of quasi-coherent sheaves from open subschemes

On a locally Noetherian scheme, the direct image of a quasi-coherent sheaf on an open subscheme is
quasi-coherent.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A sheaf of modules on a scheme whose restrictions to the members of an open cover have
presentations is quasi-coherent. -/
private theorem isQuasicoherent_of_isOpenCover (M : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) (σ : ∀ i, (M.restrict (U i).ι).Presentation) :
    SheafOfModules.IsQuasicoherent.{u} M := by
  have P (i : ι) : Nonempty (SheafOfModules.over M (U i)).Presentation := by
    let e := overEquiv (U i)
    let I : SheafOfModules.{u} (U i : Scheme.{u}).ringCatSheaf ⥤
      SheafOfModules.{u} (X.ringCatSheaf.over (U i)) := e.inverse
    have : I.IsLeftAdjoint := (e.symm.toAdjunction).isLeftAdjoint
    have : PreservesColimitsOfSize.{u, u} I := inferInstance
    let τ : (I.obj (M.restrict (U i).ι)).Presentation := (σ i).map I (e.unitIso.app _)
    let θ : I.obj (M.restrict (U i).ι) ≅ SheafOfModules.over M (U i) :=
      I.mapIso ((overFunctorEquiv (U i)).app M).symm ≪≫ (e.unitIso.app _).symm
    exact ⟨τ.ofIsIso θ.hom⟩
  have hc : (Opens.grothendieckTopology X).CoversTop U := (Opens.coversTop_iff _ _).mpr hU
  let D : SheafOfModules.QuasicoherentData.{u, u} M :=
    { I := ι, X := U, coversTop := hc, presentation := fun i => (P i).some }
  exact D.isQuasicoherent

open MathlibExt.AlgebraicGeometry.AffineVanishing MathlibExt.AlgebraicGeometry.CoherentClosure in
/-- A sheaf of modules on a scheme is quasi-coherent if every point lies in the image of an open
immersion from an affine scheme along which the sheaf restricts to a quasi-coherent sheaf. -/
theorem isQuasicoherent_of_charts (F : X.Modules)
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      x ∈ f.opensRange ∧ SheafOfModules.IsQuasicoherent.{u} (F.restrict f)) :
    SheafOfModules.IsQuasicoherent.{u} F := by
  choose R f hf hx hF using h
  have key (x : X) : Nonempty (F.restrict (f x).opensRange.ι).Presentation := by
    obtain ⟨τ⟩ := qc_presentation ((qc_iff (F.restrict (f x))).mpr (hF x))
    let g := (f x).isoOpensRange.inv
    have hg : g ≫ f x = (f x).opensRange.ι := (f x).isoOpensRange_inv_comp
    let θ : (F.restrict (f x)).restrict g ≅ F.restrict (f x).opensRange.ι :=
      ((restrictFunctorComp g (f x)).app F).symm ≪≫ (restrictFunctorCongr hg).app F
    exact ⟨presOfIso θ (presentationRestrict g τ)⟩
  refine isQuasicoherent_of_isOpenCover F (fun x : X => (f x).opensRange) ?_
    fun x => (key x).some
  rw [IsOpenCover, eq_top_iff]
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- Let `V` be a sheaf of modules on an open subscheme `U` of `X`, and let `f : Y ⟶ X` be an open
immersion factoring through an open immersion `k : Y ⟶ U`. The restriction along `f` of the direct
image of `V` is isomorphic to the restriction of `V` along `k`. -/
def pushforwardRestrictIso (U : X.Opens) (V : (U : Scheme.{u}).Modules) {Y : Scheme.{u}}
    (k : Y ⟶ U) [IsOpenImmersion k] (f : Y ⟶ X) [IsOpenImmersion f] (h : k ≫ U.ι = f) :
    ((pushforward U.ι).obj V).restrict f ≅ V.restrict k :=
  (restrictFunctorCongr h.symm).app _ ≪≫ (restrictFunctorComp k U.ι).app _ ≪≫
    (restrictFunctor k).mapIso ((restrictFunctorAdjCounitIso U.ι).app V)

private lemma bijective_map_of_eq {Y : Scheme.{u}} (V : Y.Modules) {A B : Y.Opens} (h : A ≤ B)
    (h' : A = B) : Function.Bijective (V.presheaf.map (homOfLE h).op) := by
  subst h'
  have : (homOfLE h).op = 𝟙 _ := rfl
  rw [this, CategoryTheory.Functor.map_id]
  exact Function.bijective_id

open PushforwardLocalizing in
/-- **Direct images from open subschemes.** Let `U` be an open subscheme of a locally Noetherian
scheme `X`. The direct image on `X` of a quasi-coherent sheaf on `U` is quasi-coherent. -/
theorem isQuasicoherent_pushforward_ι [IsLocallyNoetherian X] (U : X.Opens)
    (V : (U : Scheme.{u}).Modules) [SheafOfModules.IsQuasicoherent.{u} V] :
    SheafOfModules.IsQuasicoherent.{u} ((pushforward U.ι).obj V) := by
  refine isQuasicoherent_of_charts _ fun x => ?_
  obtain ⟨R, f, hf, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (Opens.mem_top x)
  refine ⟨R, f, hf, hx, ?_⟩
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
  have hN : IsNoetherianRing R := by
    have : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion f
    exact isLocallyNoetherian_Spec.mp this
  let H := ((pushforward U.ι).obj V).restrict f
  let W : (Spec R).Opens := f ⁻¹ᵁ U
  have hWc : IsCompact (W : Set (Spec R)) := NoetherianSpace.isCompact _
  obtain ⟨κ, hκ, g, hg⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact W hWc
  have hop (O : (Spec R).Opens) : U.ι ⁻¹ᵁ (f ''ᵁ (O ⊓ W)) = U.ι ⁻¹ᵁ (f ''ᵁ O) := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz.1, hzy⟩
    · rintro ⟨z, hz, hzy⟩
      refine ⟨z, ⟨hz, ?_⟩, hzy⟩
      change f z ∈ U
      rw [show f z = U.ι y from hzy]
      exact y.2
  have hbij (O : (Spec R).Opens) :
      Function.Bijective (res H (inf_le_left : O ⊓ W ≤ O)) :=
    bijective_map_of_eq V (Scheme.Hom.preimage_mono U.ι (Scheme.Hom.image_mono f inf_le_left))
      (hop O)
  refine isLocalizing_of_extends (H := H) g W hg (fun i => ?_) (fun O s hs => ?_)
    (fun s => ?_)
  · let a : R ⟶ CommRingCat.of (Localization.Away (g i)) := CommRingCat.ofHom (algebraMap R _)
    have ha : (Spec.map a).opensRange = D (g i) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]; simp [a]; rfl
    have hgW : D (g i) ≤ W := by
      rw [hg]; exact le_iSup_of_le i le_rfl
    have hr : (Spec.map a ≫ f).opensRange ≤ U := by
      rintro _ ⟨z, rfl⟩
      have hz : Spec.map a z ∈ D (g i) := by rw [← ha]; exact ⟨z, rfl⟩
      exact hgW hz
    let k : Spec (CommRingCat.of (Localization.Away (g i))) ⟶ U :=
      IsOpenImmersion.lift U.ι (Spec.map a ≫ f) (by rw [Scheme.Opens.range_ι]; exact hr)
    have hk : k ≫ U.ι = Spec.map a ≫ f := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion k := by
      have : IsOpenImmersion (k ≫ U.ι) := by rw [hk]; infer_instance
      exact IsOpenImmersion.of_comp k U.ι
    let e : H.restrict (Spec.map a) ≅ V.restrict k :=
      ((restrictFunctorComp (Spec.map a) f).app _).symm ≪≫ pushforwardRestrictIso U V k _ hk
    refine localOn_of_restrict a (g i) ha ?_
    rw [← isIso_fromTildeΓ_iff_isLocalizing, isIso_fromTildeΓ_iff]
    exact (tilde.functor _).essImage.prop_of_iso e.symm (isIso_fromTildeΓ_iff.mp inferInstance)
  · exact (hbij O).1 (hs.trans (map_zero _).symm)
  · obtain ⟨t, ht⟩ := (hbij ⊤).2 (res H inf_le_right s)
    refine ⟨t, ?_⟩
    have h := congrArg (res H (le_inf le_top le_rfl : W ≤ ⊤ ⊓ W)) ht
    simpa using h

end AlgebraicGeometry.Scheme.Modules
