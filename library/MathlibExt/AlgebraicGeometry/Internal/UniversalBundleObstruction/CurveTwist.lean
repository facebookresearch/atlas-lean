/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointLineBundle
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableFamilyFibres

@[expose] public noncomputable section

/-!
# Twisting a vector bundle down at a closed point
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}} (x : X) (F : X.Modules)

-- The fibre skyscraper of a sheaf of modules at a point.
def fibreSkyscraper : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj F)

-- The map from a sheaf of modules to its fibre skyscraper.
def fibreMap : F ⟶ fibreSkyscraper x F :=
  (Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app F

-- The twist `F(-x)`: the kernel of the map to the fibre skyscraper.
def twistDown : X.Modules := kernel (fibreMap x F)

-- The inclusion of `F(-x)` in `F`.
def twistDownι : twistDown x F ⟶ F := kernel.ι _

-- The inclusion of the twist is monic.
instance monoTwistDownι : Mono (twistDownι x F) := inferInstanceAs (Mono (kernel.ι _))

variable {x} {F}

-- The sections of any sheaf of modules over the empty open set form a subsingleton.
private theorem subsingleton_modules_bot {Y : Scheme.{u}}
    (M : Y.Modules) : Subsingleton Γ(M, ⊥) := by
  refine ⟨fun s t ↦ TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y)
    ⊥ s t fun y hy ↦ ?_⟩
  exact absurd hy (by simp)

-- The sections of the fibre skyscraper away from the point vanish.
theorem subsingleton_fibreSkyscraper {U : X.Opens} (hx : x ∉ U) :
    Subsingleton Γ(fibreSkyscraper x F, U) := by
  change Subsingleton Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj F,
    X.fromSpecResidueField x ⁻¹ᵁ U)
  rw [preimage_fromSpecResidueField_eq_bot hx]
  exact subsingleton_modules_bot _

open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing in
-- The pushforward to a point of a quasi-coherent module on the spectrum of its residue field is
-- quasi-coherent.
private theorem QC_pushforward_fromSpecResidueField (N : (Spec (X.residueField x)).Modules)
    [IsIso N.fromTildeΓ] : QC ((Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj N) := by
  intro U hU
  let j := hU.fromSpec
  let i := X.fromSpecResidueField x
  by_cases hxU : x ∈ U
  · have hr : Set.range i.base ⊆ Set.range j.base := by
      rintro _ ⟨s, rfl⟩
      rw [IsAffineOpen.range_fromSpec]
      change i s ∈ U
      rw [Scheme.fromSpecResidueField_apply]
      exact hxU
    let i' := IsOpenImmersion.lift j i hr
    have hi : i' ≫ j = i := IsOpenImmersion.lift_fac _ _ _
    let φ := Spec.preimage i'
    have hφ : Spec.map φ = i' := Spec.map_preimage _
    have e : (Scheme.Modules.restrictFunctor j).obj ((Scheme.Modules.pushforward i).obj N) ≅
        (Scheme.Modules.pushforward (Spec.map φ)).obj N :=
      (Scheme.Modules.restrictFunctor j).mapIso
          (eqToIso (congrArg (fun g ↦ (Scheme.Modules.pushforward g).obj N) hi.symm) ≪≫
          ((Scheme.Modules.pushforwardComp i' j).app _).symm) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso j).app _ ≪≫
        eqToIso (congrArg (fun g ↦ (Scheme.Modules.pushforward g).obj N) hφ.symm)
    have h1 : IsIso ((Scheme.Modules.pushforward (Spec.map φ)).obj N).fromTildeΓ :=
      isIso_fromTildeΓ_pushforward φ _
    exact (tilde.functor _).essImage.prop_of_iso e.symm (isIso_fromTildeΓ_iff.mp h1)
  · have hz : IsZero ((Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward i).obj N)) := by
      rw [IsZero.iff_id_eq_zero]
      ext V t
      have hxV : x ∉ j ''ᵁ V := fun h ↦ hxU (by
        have := j.image_le_opensRange V h
        rwa [IsAffineOpen.opensRange_fromSpec] at this)
      have : Subsingleton Γ(N, i ⁻¹ᵁ (j ''ᵁ V)) := by
        rw [preimage_fromSpecResidueField_eq_bot hxV]
        exact subsingleton_modules_bot _
      exact @Subsingleton.elim Γ(N, i ⁻¹ᵁ (j ''ᵁ V)) this _ _
    have hz' : IsZero ((tilde.functor Γ(X, U)).obj (ModuleCat.of Γ(X, U) PUnit)) :=
      Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)
    exact (tilde.functor _).essImage.prop_of_iso (hz'.iso hz) ⟨_, ⟨Iso.refl _⟩⟩

open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing in
-- The fibre skyscraper of a vector bundle is quasi-coherent.
private theorem QC_fibreSkyscraper {r : ℕ}
    (hF : IsVectorBundle F r) : QC (fibreSkyscraper x F) := by
  have hN := vb_isQuasicoherent (vb_pullback (X.fromSpecResidueField x) hF)
  have : IsIso ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj F).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((qc_iff _).mpr hN)
  exact QC_pushforward_fromSpecResidueField _

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback) in
-- At a closed point of a scheme locally of finite type over an algebraically closed field, the
-- map from a vector bundle to its fibre skyscraper is an epimorphism.
private theorem epi_fibreMap {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hx : IsClosed ({x} : Set X)) {r : ℕ} (hF : IsVectorBundle F r) :
    Epi (fibreMap x F) := by
  classical
  rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s z hz
  let i := X.fromSpecResidueField x
  by_cases hxU : x ∈ U
  · by_cases hzx : z = x
    · obtain rfl := hzx
      obtain ⟨O, hxO, e, he⟩ := hF.exists_basis z
      let V' := U ⊓ O
      have hxV' : z ∈ V' := Opens.mem_inf.mpr ⟨hxU, hxO⟩
      refine ⟨V', inf_le_left, hxV', ?_⟩
      let N := (Scheme.Modules.pullback i).obj F
      let p : Spec (X.residueField z) := IsLocalRing.closedPoint _
      have hp : i p = z := Scheme.fromSpecResidueField_apply _ _
      have hpO : i p ∈ O := by rw [hp]; exact hxO
      have hpV' : p ∈ i ⁻¹ᵁ V' := show i p ∈ V' by rw [hp]; exact hxV'
      have hspan := span_germ_localPullback_eq_top_of_span i F p hpO e
        (span_germ_eq_top e he hpO)
      let s' : Γ(N, i ⁻¹ᵁ V') := (fibreSkyscraper z F).presheaf.map (homOfLE inf_le_left).op s
      have hmem : N.presheaf.germ (i ⁻¹ᵁ V') p hpV' s' ∈ Submodule.span _ (Set.range fun j ↦
          N.presheaf.germ (i ⁻¹ᵁ O) p hpO (localPullback i F O (e j))) :=
        hspan ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
      have hb : ∀ j, ∃ b : Γ(Spec (X.residueField z), i ⁻¹ᵁ V'),
          (Spec (X.residueField z)).presheaf.germ (i ⁻¹ᵁ V') p hpV' b = c j := by
        intro j
        obtain ⟨W, hW, b, hbW⟩ := (Spec (X.residueField z)).presheaf.exists_germ_eq (c j)
        have hW' : i ⁻¹ᵁ V' ≤ W := fun q _ ↦ Subsingleton.elim p q ▸ hW
        exact ⟨(Spec (X.residueField z)).presheaf.map (homOfLE hW').op b,
          (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans hbW⟩
      choose b hb using hb
      have ha : ∀ j, ∃ a : Γ(X, V'), (evalResidue z).app V' a = b j :=
        fun j ↦ surjective_evalResidue_app f hx hxV' (b j)
      choose a ha using ha
      refine ⟨∑ j, a j • F.presheaf.map (homOfLE (inf_le_right : V' ≤ O)).op (e j), ?_⟩
      change localPullback i F V' _ = s'
      refine TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} _)
        (i ⁻¹ᵁ V') _ _ fun q hq ↦ ?_
      obtain rfl : p = q := Subsingleton.elim _ _
      rw [← hc, StableBundleModuli.Internal.localPullback_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ModulesCohomology.localPullback_smul, Scheme.Modules.germ_smul]
      have h1 : localPullback i F V' (F.presheaf.map (homOfLE (inf_le_right : V' ≤ O)).op (e j)) =
          N.presheaf.map (homOfLE (i.preimage_mono (inf_le_right : V' ≤ O))).op
            (localPullback i F O (e j)) :=
        ModulesCohomology.app_rs
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) _ (e j)
      rw [h1, TopCat.Presheaf.germ_res_apply]
      congr 1
      rw [← hb j, ← ha j]
      rfl
    · refine ⟨U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩, inf_le_left, Opens.mem_inf.mpr ⟨hz, hzx⟩, ?_⟩
      have := subsingleton_fibreSkyscraper (F := F)
        (show x ∉ U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩ from fun h ↦ h.2 rfl)
      exact ⟨0, Subsingleton.elim _ _⟩
  · have := subsingleton_fibreSkyscraper (F := F) hxU
    exact ⟨U, le_rfl, hz, 0, Subsingleton.elim _ _⟩

section Curve

open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing
open WantedExt.AlgebraicGeometry.HermitianModels (finite_sections_of_isVectorBundle)

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include f in
-- The twist `F(-x)` of a vector bundle at a closed point sits in a short exact sequence with `F`
-- and its fibre skyscraper.
private theorem shortExact_twistDown (hx : IsClosed ({x} : Set X)) {r : ℕ}
    (hF : IsVectorBundle F r) :
    (ShortComplex.mk (twistDownι x F) (fibreMap x F) (kernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
    mono_f := inferInstanceAs (Mono (kernel.ι _))
    epi_g := epi_fibreMap f hx hF }

include f in
-- The fibre skyscraper of a vector bundle at a closed point is coherent.
private theorem Coh_fibreSkyscraper (hx : IsClosed ({x} : Set X)) {r : ℕ}
    (hF : IsVectorBundle F r) :
    Coh (fibreSkyscraper x F) := by
  have hQ := QC_fibreSkyscraper (x := x) hF
  have hK : QC (twistDown x F) := fun U hU ↦ (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) (fibreMap x F)).symm
    (qc_kernel ((isQuasicoherent_iff F).mp (vb_isQuasicoherent hF) U hU) (hQ U hU) _)
  refine ⟨hQ, fun U hU ↦ ?_⟩
  have := finite_sections_of_isVectorBundle hF hU
  exact Module.Finite.of_surjective (appLin (fibreMap x F) U)
    (SectionExt.surjective_of_van (shortExact_twistDown f hx hF)
      (acy_of_isAffineOpen _ hK.isQuasicoherent hU 1 le_rfl))

include f in
-- The global sections of the fibre skyscraper of a vector bundle of rank `r` at a closed point
-- form a `k`-vector space of dimension `r`.
private theorem finrank_cohomology_zero_fibreSkyscraper (hx : IsClosed ({x} : Set X)) {r : ℕ}
    (hF : IsVectorBundle F r) : Module.finrank k (cohomology f (fibreSkyscraper x F) 0) = r := by
  let i := X.fromSpecResidueField x
  let N := (Scheme.Modules.pullback i).obj F
  have hN : IsVectorBundle N r := vb_pullback i hF
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint _
  obtain ⟨O', hpO', e', he'⟩ := hN.exists_basis p
  have hO' : (⊤ : (Spec (X.residueField x)).Opens) ≤ O' := fun q _ ↦
    Subsingleton.elim p q ▸ hpO'
  obtain ⟨b, -⟩ := he' ⊤ hO'
  have hcomp : i ≫ f = Spec.map (residueFieldIsoBase f x hx).inv :=
    (SpecMap_residueFieldIsoBase_inv f x hx).symm
  have hbij : Function.Bijective (globalScalarMap (i ≫ f)) := by
    rw [hcomp]
    unfold globalScalarMap
    rw [← Scheme.ΓSpecIso_inv_naturality]
    exact ConcreteCategory.bijective_of_isIso _
  let eR : k ≃+* Γ(Spec (X.residueField x), ⊤) := RingEquiv.ofBijective _ hbij
  rw [((sectionsFunctor f).rightDerivedZeroIsoSelf.app _).toLinearEquiv.finrank_eq]
  let M := (sectionsFunctor f).obj (fibreSkyscraper x F)
  have key : ∀ (c : k) (m : M), c • m =
      (show M from (eR c • (show Γ(N, ⊤) from m) : Γ(N, ⊤))) := by
    intro c m
    change ((show Γ(Spec (X.residueField x), ⊤) from i.app ⊤ (globalScalarMap f c)) •
      (show Γ(N, ⊤) from m) : Γ(N, ⊤)) = _
    have h1 : (show Γ(Spec (X.residueField x), ⊤) from i.app ⊤ (globalScalarMap f c)) = eR c := by
      change _ = globalScalarMap (i ≫ f) c
      rw [CurveCohomologyCalculus.globalScalarMap_comp]
      rfl
    rw [h1]
  let φ : M ≃ₗ[k] (Fin r → k) :=
    { toFun := fun m j ↦ eR.symm (b.repr (show Γ(N, ⊤) from m) j)
      invFun := fun c ↦ (show M from b.equivFun.symm fun j ↦ eR (c j))
      map_add' := fun m m' ↦ by
        ext j
        change eR.symm (b.repr ((show Γ(N, ⊤) from m) + (show Γ(N, ⊤) from m')) j) = _
        rw [map_add, Finsupp.add_apply, map_add]
        rfl
      map_smul' := fun c m ↦ by
        ext j
        rw [key]
        change eR.symm (b.repr (eR c • (show Γ(N, ⊤) from m)) j) = c * _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
      left_inv := fun m ↦ by
        change b.equivFun.symm (fun j ↦ eR (eR.symm (b.repr _ j))) = _
        simp only [RingEquiv.apply_symm_apply]
        exact b.equivFun.symm_apply_apply _
      right_inv := fun c ↦ by
        ext j
        change eR.symm (b.repr (b.equivFun.symm fun j ↦ eR (c j)) j) = c j
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
          RingEquiv.symm_apply_apply] }
  rw [φ.finrank_eq, Module.finrank_fin_fun]

section Smooth

variable [IsIntegral X] [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

omit [LocallyOfFiniteType f] in
include f in
-- At a closed point of a smooth integral proper curve over an algebraically closed field, the
-- twist `F(-x)` of a vector bundle of rank `r` is a vector bundle of rank `r`.
theorem isVectorBundle_twistDown (hx : IsClosed ({x} : Set X)) {r : ℕ}
    (hF : IsVectorBundle F r) : IsVectorBundle (twistDown x F) r := by
  have hX : topologicalKrullDim X ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hK : Coh (twistDown x F) := Coh.kernel _ (bundleCoh hF) (Coh_fibreSkyscraper f hx hF)
  obtain ⟨s, hs⟩ := exists_isVectorBundle_of_mono f hX hF hK (twistDownι x F)
  let W : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hne : (W : Set X).Nonempty := by
    by_contra h
    have h' : ∀ y : X, y = x := fun y ↦ by
      by_contra hy
      exact h ⟨y, hy⟩
    have : Subsingleton X := ⟨fun a b ↦ (h' a).trans (h' b).symm⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology X
    rw [IsProperCurve.topologicalKrullDim_eq_one f] at h0
    exact (not_le.mpr zero_lt_one) h0
  have hW : ∀ W' ≤ W, Function.Bijective ((twistDownι x F).app W') := by
    intro W' hW'
    refine ⟨SectionExt.injective_app_of_mono _ W', fun t ↦ ?_⟩
    have : Subsingleton Γ(fibreSkyscraper x F, W') :=
      subsingleton_fibreSkyscraper fun h ↦ hW' h rfl
    exact Scheme.Modules.exists_app_eq_of_shortExact (shortExact_twistDown f hx hF) W' t
      (Subsingleton.elim _ _)
  rw [rank_eq_of_bijective_app hs hF (twistDownι x F) hne hW] at hs
  exact hs

omit [LocallyOfFiniteType f] in
include f in
-- At a closed point of a smooth integral proper curve over an algebraically closed field,
-- `deg F(-x) = deg F - r` for a vector bundle `F` of rank `r`.
theorem bundleDegree_twistDown (hx : IsClosed ({x} : Set X)) {r : ℕ}
    (hF : IsVectorBundle F r) :
    bundleDegree f (twistDown x F) r (isVectorBundle_twistDown f hx hF) =
      bundleDegree f F r hF - r := by
  obtain ⟨-, h⟩ := bundleDegree_eq_add_finrank_cokernel f (isVectorBundle_twistDown f hx hF) hF
    (twistDownι x F)
  have : Epi (fibreMap x F) := epi_fibreMap f hx hF
  let e : cokernel (twistDownι x F) ≅ fibreSkyscraper x F :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (fibreMap x F)))
  have h1 : Module.finrank k (cohomology f (cokernel (twistDownι x F)) 0) = r := by
    rw [(((sectionsFunctor f).rightDerived 0).mapIso e).toLinearEquiv.finrank_eq]
    exact finrank_cohomology_zero_fibreSkyscraper f hx hF
  rw [h1] at h
  linarith

end Smooth

end Curve

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
