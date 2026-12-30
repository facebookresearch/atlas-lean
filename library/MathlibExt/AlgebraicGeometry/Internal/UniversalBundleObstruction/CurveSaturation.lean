/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree

@[expose] public section

/-!
# Saturation of subsheaves of vector bundles on curves

A coherent subsheaf of a vector bundle on a smooth integral curve over a field is contained in a
subbundle of the same rank whose quotient is a vector bundle.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CoherentClosure
open MathlibExt.AlgebraicGeometry.AffineVanishing

universe u

-- A subsheaf of a quasi-coherent module on `Spec R` is quasi-coherent as soon as every global
-- section lying in it over the basic open of `a` lies in it after multiplication by a power of
-- `a`.
private theorem qc_of_mono {R : CommRingCat.{u}} {J E : (Spec R).Modules} (κ : J ⟶ E) [Mono κ]
    (hE : qc R E)
    (h : ∀ (a : R) (s : (modulesSpecToSheaf.obj E).presheaf.obj (op ⊤))
      (y : (modulesSpecToSheaf.obj J).presheaf.obj (op (PrimeSpectrum.basicOpen a))),
      ((modulesSpecToSheaf.map κ).hom.app _).hom y =
        ((modulesSpecToSheaf.obj E).presheaf.map (PrimeSpectrum.basicOpen a).leTop.op).hom s →
      ∃ (n : ℕ) (t : (modulesSpecToSheaf.obj J).presheaf.obj (op ⊤)),
        ((modulesSpecToSheaf.map κ).hom.app _).hom t = a ^ n • s) : qc R J := by
  have hE' := (isIso_fromTildeΓ_iff_isLocalizing E).mp (isIso_fromTildeΓ_iff.mpr hE)
  refine isIso_fromTildeΓ_iff.mp ((isIso_fromTildeΓ_iff_isLocalizing J).mpr fun a ↦ ?_)
  let κ' := (modulesSpecToSheaf.map κ).hom
  let ρJ := ((modulesSpecToSheaf.obj J).presheaf.map (PrimeSpectrum.basicOpen a).leTop.op).hom
  let ρE := ((modulesSpecToSheaf.obj E).presheaf.map (PrimeSpectrum.basicOpen a).leTop.op).hom
  have hEa : IsLocalizedModule (.powers a) ρE := hE' a
  have hinj : ∀ U, Function.Injective (κ'.app U).hom := fun U ↦
    SectionExt.injective_app_of_mono κ U.unop
  have nat : ∀ t, (κ'.app _).hom (ρJ t) = ρE ((κ'.app _).hom t) := fun t ↦
    congr($(κ'.naturality (PrimeSpectrum.basicOpen a).leTop.op) t)
  change IsLocalizedModule (.powers a) ρJ
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun {t₁ t₂} ht ↦ ?_⟩
  · obtain ⟨_, n, rfl⟩ := x
    have h1 := J.isUnit_algebraMap_end_of_le_basicOpen a (le_refl (PrimeSpectrum.basicOpen a))
    change IsUnit (algebraMap R (Module.End R _) (a ^ n))
    rw [map_pow]
    exact h1.pow n
  · obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hs⟩ := hEa.surj ((κ'.app _).hom y)
    obtain ⟨m, t, ht⟩ := h a s (a ^ n • y) ((map_smul _ _ _).trans hs)
    refine ⟨⟨t, ⟨a ^ (m + n), m + n, rfl⟩⟩, hinj _ ?_⟩
    change (κ'.app _).hom (a ^ (m + n) • y) = (κ'.app _).hom (ρJ t)
    rw [nat, ht, map_smul, map_smul]
    have hs' : a ^ n • (κ'.app _).hom y = ρE s := hs
    rw [← hs', smul_smul, pow_add]
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := hEa.exists_of_eq (x₁ := (κ'.app _).hom t₁)
      (x₂ := (κ'.app _).hom t₂) (by
        change ρE _ = ρE _
        rw [← nat, ← nat]
        exact congrArg _ ht)
    refine ⟨⟨a ^ n, n, rfl⟩, hinj _ ?_⟩
    change (κ'.app _).hom (a ^ n • t₁) = (κ'.app _).hom (a ^ n • t₂)
    rw [map_smul, map_smul]
    exact hn

-- The map from a sheaf of modules to the pushforward of its restriction to an open set.
private noncomputable def toRestrict {X : Scheme.{u}} (Q : X.Modules) (V : X.Opens) :
    Q ⟶ (Scheme.Modules.pushforward V.ι).obj ((Scheme.Modules.restrictFunctor V.ι).obj Q) :=
  (Scheme.Modules.restrictAdjunction V.ι).unit.app Q

-- A section is killed by restriction to `V` exactly when it vanishes on the intersection
-- with `V`.
private theorem toRestrict_app_eq_zero_iff {X : Scheme.{u}}
    (Q : X.Modules) (V U : X.Opens) (q : Γ(Q, U)) :
    (toRestrict Q V).app U q = 0 ↔
      Q.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op q = 0 := by
  have h : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  have hres {A B : X.Opens} (hAB : A = B) (hA : A ≤ U) (hB : B ≤ U) :
      Q.presheaf.map (homOfLE hA).op q = 0 ↔ Q.presheaf.map (homOfLE hB).op q = 0 := by
    subst hAB
    rfl
  have e : (toRestrict Q V).app U =
      Q.presheaf.map (homOfLE (V.ι.image_preimage_le U)).op :=
    Scheme.Modules.restrictAdjunction_unit_app_app V.ι Q U
  have e' := ConcreteCategory.congr_hom e q
  exact (iff_of_eq (congrArg (· = 0) e')).trans (hres h (V.ι.image_preimage_le U) inf_le_left)

-- The part of a sheaf of modules `E` that maps to zero in a quotient over an open set `V`.
private noncomputable def saturation {X : Scheme.{u}} {E Q : X.Modules} (π : E ⟶ Q) (V : X.Opens) :
    X.Modules := kernel (π ≫ toRestrict Q V)

-- The inclusion of the saturation.
private noncomputable def saturationι {X : Scheme.{u}} {E Q : X.Modules} (π : E ⟶ Q) (V : X.Opens) :
    saturation π V ⟶ E := kernel.ι _

-- The inclusion of the saturation is monic.
private instance monoSaturationι {X : Scheme.{u}} {E Q : X.Modules} (π : E ⟶ Q) (V : X.Opens) :
    Mono (saturationι π V) := inferInstanceAs (Mono (kernel.ι _))

-- The sections of the saturation are the sections of `E` whose image in the quotient vanishes on
-- the intersection with `V`.
private theorem exists_saturationι_app_eq_iff {X : Scheme.{u}} {E Q : X.Modules} (π : E ⟶ Q)
    (V U : X.Opens) (s : Γ(E, U)) :
    (∃ t, (saturationι π V).app U t = s) ↔
      Q.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (π.app U s) = 0 := by
  rw [← toRestrict_app_eq_zero_iff]
  let T : ShortComplex X.Modules :=
    .mk (saturationι π V) (π ≫ toRestrict Q V) (kernel.condition _)
  have hT : T.Exact := T.exact_of_f_is_kernel (kernelIsKernel _)
  constructor
  · rintro ⟨t, rfl⟩
    exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) T.zero) t)
  · intro hs
    let G : X.Modules ⥤ ModuleCat.{u} Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
    have : PreservesFiniteLimits G :=
      SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := X.ringCatSheaf) (op U)
    have : Mono T.f := inferInstanceAs (Mono (saturationι π V))
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (hT.map_of_mono_of_preservesKernel G inferInstance inferInstance) s hs

-- The condition that a section over an open subset of `V` vanishes as soon as it vanishes on a
-- smaller nonempty open set.
private def DeterminedGenerically {X : Scheme.{u}} (Q : X.Modules) (V : X.Opens) : Prop :=
  ∀ ⦃U W : X.Opens⦄ (hWU : W ≤ U), U ≤ V → Nonempty W → ∀ q : Γ(Q, U),
    Q.presheaf.map (homOfLE hWU).op q = 0 → q = 0

-- On an integral scheme, the saturation of a quasi-coherent `E` is quasi-coherent when sections of
-- the quotient over open subsets of the nonempty open set `V` are determined generically.
private theorem QC_saturation {X : Scheme.{u}} [IsIntegral X] {E Q : X.Modules} (π : E ⟶ Q)
    {V : X.Opens} (hV : Nonempty V) (hQ : DeterminedGenerically Q V) (hE : QC E) :
    QC (saturation π V) := by
  intro U hU
  let j := hU.fromSpec
  have hm : Mono ((Scheme.Modules.restrictFunctor j).map (saturationι π V)) := inferInstance
  refine qc_of_mono ((Scheme.Modules.restrictFunctor j).map (saturationι π V)) (hE U hU)
    fun a s y hy ↦ ?_
  let D : X.Opens := j ''ᵁ PrimeSpectrum.basicOpen a
  let T : X.Opens := j ''ᵁ ⊤
  have hDT : D ≤ T := j.image_mono le_top
  let s' : Γ(E, T) := s
  let y' : Γ(saturation π V, D) := y
  have hy' : (saturationι π V).app D y' = E.presheaf.map (homOfLE hDT).op s' := hy
  by_cases hD : Nonempty D
  · refine ⟨0, ?_⟩
    have h1 := (exists_saturationι_app_eq_iff π V D _).mp ⟨y', hy'⟩
    have hne : Nonempty ((D ⊓ V : X.Opens) : Set X) := by
      obtain ⟨x, hx⟩ := hD
      obtain ⟨z, hz⟩ := hV
      exact (nonempty_preirreducible_inter D.isOpen V.isOpen ⟨x, hx⟩ ⟨z, hz⟩).to_subtype
    have h2 : Q.presheaf.map (homOfLE (inf_le_left : T ⊓ V ≤ T)).op (π.app T s') = 0 := by
      refine hQ (inf_le_inf_right V hDT) inf_le_right hne _ ?_
      have h3 : π.app D (E.presheaf.map (homOfLE hDT).op s') =
          Q.presheaf.map (homOfLE hDT).op (π.app T s') :=
        ConcreteCategory.congr_hom (π.mapPresheaf.naturality (homOfLE hDT).op) s'
      rw [h3] at h1
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp] at h1 ⊢
      exact h1
    obtain ⟨t, ht⟩ := (exists_saturationι_app_eq_iff π V T s').mpr h2
    exact ⟨t, (ht : _ = s).trans (by rw [pow_zero, one_smul])⟩
  · have ha : a = 0 := by
      have hb : PrimeSpectrum.basicOpen a = ⊥ := by
        rw [eq_bot_iff]
        exact fun x hx ↦ hD ⟨⟨j x, x, hx, rfl⟩⟩
      exact (PrimeSpectrum.basicOpen_eq_bot_iff a).mp hb |>.eq_zero
    refine ⟨1, 0, ?_⟩
    rw [ha, pow_one, zero_smul, map_zero]

-- On an integral locally noetherian scheme, the saturation of a coherent module is coherent when
-- sections of the quotient over open subsets of the nonempty open set `V` are determined
-- generically.
private theorem Coh_saturation {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {E Q : X.Modules}
    (π : E ⟶ Q) {V : X.Opens} (hV : Nonempty V) (hQ : DeterminedGenerically Q V) (hE : Coh E) :
    Coh (saturation π V) := by
  refine ⟨QC_saturation π hV hQ hE.1, fun U hU ↦ ?_⟩
  have := hE.2 U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact Module.Finite.of_injective (appLin (saturationι π V) U)
    (SectionExt.injective_app_of_mono _ U)

-- On an integral scheme, a section of `E` lies in the saturation as soon as a nonzero multiple of
-- it does, when sections of the quotient over open subsets of the nonempty open set `V` are
-- determined generically.
private theorem exists_saturationι_app_eq_of_smul {X : Scheme.{u}} [IsIntegral X] {E Q : X.Modules}
    (π : E ⟶ Q) {V : X.Opens} (hV : Nonempty V) (hQ : DeterminedGenerically Q V) {U : X.Opens}
    {a : Γ(X, U)} (ha : a ≠ 0) (s : Γ(E, U))
    (h : ∃ t, (saturationι π V).app U t = a • s) : ∃ t, (saturationι π V).app U t = s := by
  rw [exists_saturationι_app_eq_iff] at h ⊢
  let D := X.basicOpen a
  have hDU : D ≤ U := X.basicOpen_le a
  have hD : (D : Set X).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha ?_
    exact (basicOpen_eq_bot_iff a).mp (Opens.ext h0)
  have hne : Nonempty ((D ⊓ V : X.Opens) : Set X) := by
    obtain ⟨z, hz⟩ := hV
    exact (nonempty_preirreducible_inter D.isOpen V.isOpen hD ⟨z, hz⟩).to_subtype
  refine hQ (inf_le_inf_right V hDU) inf_le_right hne _ ?_
  have res (q : Γ(Q, U)) :
      Q.presheaf.map (homOfLE (inf_le_inf_right V hDU)).op
        (Q.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op q) =
      Q.presheaf.map (homOfLE (inf_le_left.trans hDU : D ⊓ V ≤ U)).op q := by
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  have h1 := congrArg (Q.presheaf.map (homOfLE (inf_le_inf_right V hDU)).op) h
  rw [res, map_zero, Scheme.Modules.Hom.app_smul, Scheme.Modules.map_smul] at h1
  have hu : IsUnit (X.presheaf.map (homOfLE (inf_le_left.trans hDU : D ⊓ V ≤ U)).op a) := by
    have h2 := (X.toRingedSpace.isUnit_res_basicOpen a).map
      (X.presheaf.map (homOfLE (inf_le_left : D ⊓ V ≤ D)).op).hom
    convert h2 using 1
    exact ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE hDU).op (homOfLE (inf_le_left : D ⊓ V ≤ D)).op) a
  rw [res]
  exact (hu.smul_eq_zero).mp h1

-- On a smooth integral scheme of dimension at most one over a field, the quotient of a coherent
-- module by a saturation is a vector bundle when sections of the quotient over open subsets of the
-- nonempty open set `V` are determined generically.
private theorem exists_isVectorBundle_cokernel_saturationι {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [Smooth f] (hX : topologicalKrullDim X ≤ 1)
    {E Q : X.Modules} (π : E ⟶ Q) {V : X.Opens} (hV : Nonempty V)
    (hQ : DeterminedGenerically Q V) (hE : Coh E) :
    ∃ s, IsVectorBundle (cokernel (saturationι π V)) s := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hJ := Coh_saturation π hV hQ hE
  have hC : Coh (cokernel (saturationι π V)) := Coh.cokernel _ hJ hE
  let S : ShortComplex X.Modules := .mk (saturationι π V) (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  refine exists_isVectorBundle_of_projective _ hC.1.isQuasicoherent hC.2 fun U hU ↦ ?_
  by_cases hne : Nonempty U
  · have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have := hC.2 U hU
    have : Module.IsTorsionFree Γ(X, U) Γ(cokernel (saturationι π V), U) := by
      refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a m h ↦
        or_iff_not_imp_left.mpr fun ha ↦ ?_
      obtain ⟨s, rfl⟩ := SectionExt.surjective_of_van hS
        (acy_of_isAffineOpen _ hJ.1.isQuasicoherent hU 1 le_rfl) m
      have h1 : S.g.app U (a • s) = 0 := (Scheme.Modules.Hom.app_smul S.g a s).trans h
      obtain ⟨t, ht⟩ := exists_saturationι_app_eq_of_smul π hV hQ ha s
        (Scheme.Modules.exists_app_eq_of_shortExact hS U _ h1)
      rw [← ht]
      exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) S.zero) t)
    exact projective_of_isPrincipalIdealRing_localization fun I _ ↦
      isPrincipalIdealRing_localization_sections f hX hU I
  · have hs : Subsingleton Γ(X, U) := by
      have hb : U = ⊥ := by
        ext x
        exact ⟨fun hx ↦ absurd ⟨⟨x, hx⟩⟩ hne, fun hx ↦ hx.elim⟩
      subst hb
      exact CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
    have : Subsingleton Γ(cokernel (saturationι π V), U) := Module.subsingleton Γ(X, U) _
    infer_instance

-- Restriction maps of the restriction of a sheaf of modules to an open set.
private theorem restrictFunctor_map_apply {X : Scheme.{u}} (F : X.Modules) (V : X.Opens)
    {A B : (V : Scheme.{u}).Opens} (h : A ≤ B) (q : Γ(F, V.ι ''ᵁ B)) :
    (((Scheme.Modules.restrictFunctor V.ι).obj F).presheaf.map (homOfLE h).op
      (q : Γ((Scheme.Modules.restrictFunctor V.ι).obj F, B)) : Γ(F, V.ι ''ᵁ A)) =
      F.presheaf.map (homOfLE (V.ι.image_mono h)).op q := rfl

-- A sheaf of modules that is trivial over an open subset `V` of an integral scheme has sections
-- over subsets of `V` that are determined generically.
private theorem determinedGenerically_of_trivial {X : Scheme.{u}} [IsIntegral X] {Q : X.Modules}
    {V : X.Opens} {n : ℕ}
    (i : (Scheme.Modules.pullback V.ι).obj Q ≅ trivialBundle V n) : DeterminedGenerically Q V := by
  intro U W hWU hUV hW q hq
  obtain ⟨x, hx⟩ := hW
  have : Nonempty (V : Scheme.{u}) := ⟨⟨x, hUV (hWU hx)⟩⟩
  have : IsIntegral (V : Scheme.{u}) := inferInstance
  let P := (Scheme.Modules.restrictFunctor V.ι).obj Q
  have hP : IsVectorBundle P n := vb_of_iso (isVectorBundle_trivialBundle _ n)
    (i.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app Q)
  have himg {A : X.Opens} (hA : A ≤ V) : V.ι ''ᵁ (V.ι ⁻¹ᵁ A) = A := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hA]
  let U' := V.ι ⁻¹ᵁ U
  let W' := V.ι ⁻¹ᵁ W
  have hWU' : W' ≤ U' := V.ι.preimage_mono hWU
  let q' : Γ(P, U') := Q.presheaf.map (homOfLE (himg hUV).le).op q
  let x' : (V : Scheme.{u}) := ⟨x, hUV (hWU hx)⟩
  have hxW : x' ∈ W' := hx
  have h1 : P.presheaf.map (homOfLE hWU').op q' = 0 := by
    refine (restrictFunctor_map_apply Q V hWU' _).trans ?_
    refine (ModulesCohomology.res_res Q _ _
      (homOfLE ((himg (hWU.trans hUV)).le.trans hWU)) q).trans ?_
    rw [← ModulesCohomology.res_res Q (homOfLE hWU) (homOfLE (himg (hWU.trans hUV)).le) _ q,
      hq, map_zero]
    rfl
  have h3 : q' = 0 := by
    refine Scheme.Modules.eq_zero_of_germ_eq_zero hP q' (hWU' hxW) ?_
    rw [← TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE hWU') x' hxW q', h1, map_zero]
  have h4 : Q.presheaf.map (homOfLE (himg hUV).ge).op (q' : Γ(Q, V.ι ''ᵁ U')) = q :=
    map_map_of_eq Q (himg hUV).symm q
  rw [← h4]
  exact (congrArg _ h3).trans (map_zero _)

-- Vector bundles with a map that is bijective on sections over the subsets of a nonempty open set
-- have the same rank.
theorem rank_eq_of_bijective_app {X : Scheme.{u}} [IsIntegral X] {F E : X.Modules} {m n : ℕ}
    (hF : IsVectorBundle F m) (hE : IsVectorBundle E n) (i : F ⟶ E) {W : X.Opens}
    (hne : (W : Set X).Nonempty) (hW : ∀ W' ≤ W, Function.Bijective (i.app W')) : m = n := by
  have hη : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.2).mpr (by simpa using hne)
  obtain ⟨V₁, h₁, _, k₁⟩ := hF.exists_basis (genericPoint X)
  obtain ⟨V₂, h₂, _, k₂⟩ := hE.exists_basis (genericPoint X)
  let U := W ⊓ (V₁ ⊓ V₂)
  have : Nonempty (U : Scheme.{u}) := ⟨⟨_, hη, h₁, h₂⟩⟩
  obtain ⟨b, -⟩ := k₁ U (inf_le_right.trans inf_le_left)
  obtain ⟨c, -⟩ := k₂ U (inf_le_right.trans inf_le_right)
  let e := LinearEquiv.ofBijective (appLin i U) (hW U inf_le_left)
  have h := e.finrank_eq
  rwa [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c, Fintype.card_fin,
    Fintype.card_fin] at h

-- **Saturation on a smooth curve.** On a smooth integral scheme of dimension at most one over a
-- field, a coherent subsheaf `I` of a vector bundle `E` of rank `r` is contained in a vector bundle
-- `J` of the same rank `t` for which `E / J` is a vector bundle of rank `r - t`.
theorem exists_saturation {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [Smooth f] (hX : topologicalKrullDim X ≤ 1) {I E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r) (hEc : Coh E) (hI : Coh I) (i : I ⟶ E) [Mono i] :
    ∃ (t : ℕ) (J : X.Modules) (ι : I ⟶ J) (κ : J ⟶ E), Mono ι ∧ Mono κ ∧ ι ≫ κ = i ∧ t ≤ r ∧
      IsVectorBundle I t ∧ IsVectorBundle J t ∧ IsVectorBundle (cokernel κ) (r - t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hηV, n, ⟨j⟩⟩ := exists_trivial_genericPoint (cokernel i) (Coh.cokernel i hI hEc)
  have hV : Nonempty V := ⟨⟨_, hηV⟩⟩
  have hQ := determinedGenerically_of_trivial j
  let π := cokernel.π i
  let κ := saturationι π V
  let ι : I ⟶ saturation π V := kernel.lift _ i (by
    rw [← Category.assoc, cokernel.condition, zero_comp])
  have hικ : ι ≫ κ = i := kernel.lift_ι _ _ _
  have hι : Mono ι := by
    have : Mono (ι ≫ κ) := by rw [hικ]; infer_instance
    exact mono_of_mono ι κ
  obtain ⟨t, ht⟩ := exists_isVectorBundle_of_mono f hX hE hI i
  obtain ⟨t', ht'⟩ := exists_isVectorBundle_of_mono f hX hE (Coh_saturation π hV hQ hEc) κ
  obtain ⟨c, hc⟩ := exists_isVectorBundle_cokernel_saturationι f hX π hV hQ hEc
  let T : ShortComplex X.Modules := .mk i π (cokernel.condition i)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hbij : ∀ W ≤ V, Function.Bijective (ι.app W) := by
    intro W hW
    refine ⟨SectionExt.injective_app_of_mono ι W, fun s ↦ ?_⟩
    have h1 := (exists_saturationι_app_eq_iff π V W (κ.app W s)).mp ⟨s, rfl⟩
    have h2 : π.app W (κ.app W s) = 0 := by
      rw [← map_map_of_eq _ (inf_eq_left.mpr hW).symm (π.app W (κ.app W s)), h1, map_zero]
    obtain ⟨y, hy⟩ := Scheme.Modules.exists_app_eq_of_shortExact hT W _ h2
    refine ⟨y, SectionExt.injective_app_of_mono κ W ?_⟩
    rw [← hy]
    exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ W) hικ) y)
  have htt : t = t' := rank_eq_of_bijective_app ht ht' ι ⟨_, hηV⟩ hbij
  subst htt
  let S : ShortComplex X.Modules := .mk κ (cokernel.π κ) (cokernel.condition κ)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel κ }
  have hr : r = t + c := rank_eq_add_of_shortExact S hS ht' hE hc
  refine ⟨t, _, ι, κ, hι, inferInstance, hικ, by omega, ht, ht', ?_⟩
  rwa [show r - t = c by omega]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
