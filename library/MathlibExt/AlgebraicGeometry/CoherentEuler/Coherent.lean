/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import MathlibExt.AlgebraicGeometry.CoherentEuler.EulerCharacteristic
public import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import MathlibExt.CategoryTheory.Abelian.KernelImage
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.Devissage
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections

/-!
# Quasi-coherent and coherent sheaves through their sections over affine open subsets

`IsCoh F` is the condition `IsQC F` together with finite generation of `Γ(F, U)` over `Γ(X, U)` for
every affine open subset `U`; it is meant for locally Noetherian schemes.

* `IsQC.isQuasicoherent`: a sheaf of modules with `IsQC` is quasi-coherent.
* `IsQC.of_local`: `IsQC` can be checked on small affine open subsets.
* `IsCoh.kernel`, `IsCoh.image`, `IsCoh.cokernel`, `IsCoh.of_X₁_X₃`: on a locally Noetherian scheme,
  coherent sheaves are stable under kernels, images, cokernels and extensions.
* `isCoh_structureModule`: the structure sheaf is coherent in this sense.
* `IsCoh.pushforward`: direct images along closed immersions keep `IsCoh`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt AffineVanishing
open CoherentClosure (appLin)
open CoherentCohomologyFinite (essImage_tilde_iff_isLocalizedModule isLocalizedModule_basicOpen_iff)

universe u

variable {X : Scheme.{u}}

/-! ### Restriction of sections to basic open subsets -/

-- Restriction of sections of `F` along an inclusion of opens.
abbrev rs (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s : Γ(F, U)) : Γ(F, V) :=
  F.presheaf.map (homOfLE h).op s

-- Restriction of functions along an inclusion of opens.
abbrev ro {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op a

theorem rs_rs (F : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(F, U)) :
    rs F h' (rs F h s) = rs F (h'.trans h) s := res_res F _ _ _ s

theorem ro_ro {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(X, U)) :
    ro h' (ro h s) = ro (h'.trans h) s := res_res' _ _ _ s

/-- Restriction of sections is semilinear over the restriction of functions: this is
`AlgebraicGeometry.Scheme.Modules.map_smul`. -/
theorem rs_smul (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (s : Γ(F, U)) :
    rs F h (a • s) = ro h a • rs F h s := Scheme.Modules.map_smul _ _ _ _

theorem rs_self (F : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(F, U)) : rs F h s = s := by
  have : (homOfLE h).op = 𝟙 (op U) := rfl
  rw [rs, this, CategoryTheory.Functor.map_id]
  rfl

theorem app_rs {F G : X.Modules} (φ : F ⟶ G) {V U : X.Opens} (h : V ≤ U) (s : Γ(F, U)) :
    φ.app V (rs F h s) = rs G h (φ.app U s) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s

theorem ro_pow {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (n : ℕ) :
    ro h (a ^ n) = ro h a ^ n := map_pow _ _ _

theorem rs_zero (F : X.Modules) {V U : X.Opens} (h : V ≤ U) : rs F h (0 : Γ(F, U)) = 0 :=
  map_zero _

theorem rs_sub (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s t : Γ(F, U)) :
    rs F h (s - t) = rs F h s - rs F h t := map_sub _ _ _

theorem rs_add (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s t : Γ(F, U)) :
    rs F h (s + t) = rs F h s + rs F h t := map_add _ _ _

theorem IsQC.tors' {F : X.Modules} (hF : IsQC F) {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (s : Γ(F, U)) (h : rs F (X.basicOpen_le f) s = 0) : ∃ n : ℕ, f ^ n • s = 0 :=
  hF.tors hU f s h

theorem IsQC.ext' {F : X.Modules} (hF : IsQC F) {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)) :
    ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t :=
  hF.ext hU f t

theorem IsQC.mk' {F : X.Modules}
    (tors : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (s : Γ(F, U)),
      rs F (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n • s = 0)
    (ext : ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
      ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t) :
    IsQC F := ⟨tors, ext⟩

/-! ### Comparison with quasi-coherence -/

theorem rs_eq_zero_of_eq (F : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ U)
    (e : W = V) (s : Γ(F, U)) (hs : rs F h s = 0) : rs F h' s = 0 := by
  subst e; exact hs

/-- For a sheaf of modules `F` on a scheme `X`, the localization conditions on sections over affine
opens are equivalent to the restriction of `F` to each affine open being isomorphic to the sheaf
associated to a module. -/
private theorem isQC_iff_QC {F : X.Modules} : IsQC F ↔ CoherentClosure.QC F := by
  constructor
  · intro h U hU
    exact (essImage_tilde_iff_isLocalizedModule F hU).2 fun f ↦
      (isLocalizedModule_basicOpen_iff F f).2 ⟨h.tors hU f, h.ext hU f⟩
  · intro h
    have h' (U : X.Opens) (hU : IsAffineOpen U) (f : Γ(X, U)) :=
      (isLocalizedModule_basicOpen_iff F f).1
        ((essImage_tilde_iff_isLocalizedModule F hU).1 (h U hU) f)
    exact ⟨fun U hU f ↦ (h' U hU f).1, fun U hU f ↦ (h' U hU f).2⟩

/-- **Quasi-coherence from the sections over affine open subsets.** Let `F` be a sheaf of modules on
a scheme `X`. Suppose that, for every affine open subset `U` of `X` and every function `a` on `U`,
each section of `F` over `U` that is zero on the locus `D(a)` where `a` is invertible is killed by a
power of `a`, and each section of `F` over `D(a)` has a multiple by a power of `a` that is the
restriction of a section over `U` (`IsQC`). Then `F` is quasi-coherent. -/
theorem IsQC.isQuasicoherent {F : X.Modules} (hF : IsQC F) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F :=
  (isQC_iff_QC.1 hF).isQuasicoherent

/-! ### Two out of three -/

section TwoOfThree

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)
include hS

theorem IsQC.app_surjective (h₁ : IsQC S.X₁) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) := by
  exact surjective_of_van hS (acy_of_isAffineOpen S.X₁ h₁.isQuasicoherent hU 1 le_rfl)

private theorem IsQC.of_X₁_X₂ (h₁ : IsQC S.X₁) (h₂ : IsQC S.X₂) : IsQC S.X₃ := by
  refine isQC_iff_QC.2 fun U hU ↦ ?_
  have h := hS.map_of_exact (Scheme.Modules.restrictFunctor hU.fromSpec)
  exact (tilde.functor _).essImage.prop_of_iso
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) h.gIsCokernel)
    (qc_cokernel (isQC_iff_QC.1 h₁ U hU) (isQC_iff_QC.1 h₂ U hU) _)

private theorem IsQC.of_X₁_X₃ (h₁ : IsQC S.X₁) (h₃ : IsQC S.X₃) : IsQC S.X₂ :=
  isQC_iff_QC.2 fun U hU ↦
    CoherentClosure.qc_ext (hS.map_of_exact (Scheme.Modules.restrictFunctor hU.fromSpec))
      (isQC_iff_QC.1 h₁ U hU) (isQC_iff_QC.1 h₃ U hU)

end TwoOfThree

private theorem IsQC.of_iso {F G : X.Modules} (e : F ≅ G) (hF : IsQC F) : IsQC G :=
  isQC_iff_QC.2 fun U hU ↦ (tilde.functor _).essImage.prop_of_iso
    ((Scheme.Modules.restrictFunctor hU.fromSpec).mapIso e) (isQC_iff_QC.1 hF U hU)

/-! ### Locality -/

-- The quasi-coherence condition over one open subset.
def QCAt (F : X.Modules) (U : X.Opens) : Prop :=
  (∀ (f : Γ(X, U)) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n • s = 0) ∧
  ∀ (f : Γ(X, U)) (t : Γ(F, X.basicOpen f)),
    ∃ (n : ℕ) (s : Γ(F, U)), rs F (X.basicOpen_le f) s = ro (X.basicOpen_le f) f ^ n • t

/-- Two sections of a sheaf of modules that agree on the members of an open cover are equal: this is
a case of `TopCat.Sheaf.eq_of_locally_eq'`. -/
theorem eq_of_cover (F : X.Modules) {ι : Type u} {U : X.Opens} (W : ι → X.Opens)
    (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) {s t : Γ(F, U)}
    (h : ∀ i, rs F (hW i) s = rs F (hW i) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ W U (fun i ↦ homOfLE (hW i)) hU s t h

/-- Sections of a sheaf of modules on the members of an open cover that agree on the pairwise
intersections come from a section: this is the existence part of
`TopCat.Sheaf.existsUnique_gluing'`. -/
theorem exists_glue_cover (F : X.Modules) {ι : Type u} {U : X.Opens} (W : ι → X.Opens)
    (hW : ∀ i, W i ≤ U) (hU : U ≤ ⨆ i, W i) (s : ∀ i, Γ(F, W i))
    (h : ∀ i j, rs F (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      rs F (inf_le_right : W i ⊓ W j ≤ W j) (s j)) :
    ∃ t : Γ(F, U), ∀ i, rs F (hW i) t = s i :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩ W U (fun i ↦ homOfLE (hW i)) hU s
    h).exists

-- Every open cover of an affine open subset is refined by a finite cover by basic open
-- subsets.
theorem exists_basicOpen_cover {U : X.Opens} (hU : IsAffineOpen U) (P : X.Opens → Prop)
    (hP : ∀ V W : X.Opens, W ≤ V → P V → P W) (h : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ P V) :
    ∃ t : Finset Γ(X, U), Ideal.span (t : Set Γ(X, U)) = ⊤ ∧ ∀ g ∈ t, P (X.basicOpen g) := by
  let S : Set Γ(X, U) := {g | P (X.basicOpen g)}
  have hS : Ideal.span S = ⊤ := by
    refine hU.self_le_iSup_basicOpen_iff.1 fun x hx ↦ ?_
    obtain ⟨V, hxV, hV⟩ := h x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    exact Opens.mem_iSup.2 ⟨⟨g, hP _ _ hgV hV⟩, hxg⟩
  obtain ⟨t, htS, ht⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
  exact ⟨t, ht, fun g hg ↦ htS hg⟩

-- Quasi-coherence is local.
theorem IsQC.of_local {F : X.Modules}
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W : X.Opens, IsAffineOpen W → W ≤ V → QCAt F W) :
    IsQC F := by
  refine isQC_iff_QC.2 fun U hU ↦ (essImage_tilde_iff_isLocalizedModule F hU).2 fun f ↦ ?_
  refine Scheme.Modules.isLocalizedModule_basicOpen_of_locally F U f ?_ hU
  intro x
  obtain ⟨V, hxV, hV⟩ := h x
  refine ⟨V, hxV, fun W hW hWV g ↦ ?_⟩
  exact (isLocalizedModule_basicOpen_iff F g).2 ⟨(hV W hW hWV).1 g, (hV W hW hWV).2 g⟩

/-! ### Kernels, images and cokernels -/

theorem IsQC.of_zero {F : X.Modules} (hF : IsZero F) : IsQC F := by
  have (U : X.Opens) : Subsingleton Γ(F, U) := by
    refine subsingleton_of_forall_eq 0 fun s ↦ ?_
    obtain ⟨φ, rfl⟩ := (secEquiv U F).surjective s
    rw [hF.eq_of_tgt φ 0, secEquiv_eq]
    rfl
  exact .mk' (fun U _ f s _ ↦ ⟨0, Subsingleton.elim _ _⟩)
    fun U _ f t ↦ ⟨0, 0, Subsingleton.elim _ _⟩

section Coherent

variable {F G : X.Modules} (φ : F ⟶ G)

theorem IsQC.kernel (hF : IsQC F) (hG : IsQC G) : IsQC (kernel φ) :=
  isQC_iff_QC.2 fun U hU ↦ (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) φ).symm
    (CoherentClosure.qc_kernel (isQC_iff_QC.1 hF U hU) (isQC_iff_QC.1 hG U hU) _)

private theorem IsQC.image (hF : IsQC F) (hG : IsQC G) : IsQC (Abelian.image φ) :=
  IsQC.of_X₁_X₂ (Abelian.kernelImageSES_shortExact φ) (hF.kernel φ hG) hF

theorem IsQC.cokernel (hF : IsQC F) (hG : IsQC G) : IsQC (cokernel φ) :=
  IsQC.of_X₁_X₂ (ShortComplex.kernelSequence_shortExact (cokernel.π φ)) (hF.image φ hG) hG

-- Coherent sheaves of modules: quasi-coherent, with finitely generated modules of sections over
-- affine open subsets. (On a locally noetherian scheme.)
structure IsCoh (F : X.Modules) : Prop where
  isQC : IsQC F
  finite : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)

theorem IsCoh.of_iso (e : F ≅ G) (hF : IsCoh F) : IsCoh G where
  isQC := hF.isQC.of_iso e
  finite U hU := by
    have := hF.finite U hU
    refine Module.Finite.of_surjective (appLin e.hom U) fun s ↦ ⟨e.inv.app U s, ?_⟩
    change (e.inv ≫ e.hom).app U s = s
    rw [e.inv_hom_id]
    rfl

variable [IsLocallyNoetherian X]

theorem isNoetherianRing_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩

private theorem IsCoh.of_mono [Mono φ] (hF : IsQC F) (hG : IsCoh G) : IsCoh F where
  isQC := hF
  finite U hU := by
    have := hG.finite U hU
    have := isNoetherianRing_of_isAffineOpen hU
    exact Module.Finite.of_injective (appLin φ U) (injective_app_of_mono φ U)

omit [IsLocallyNoetherian X] in
theorem IsCoh.of_X₁_X₂ {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsQC S.X₁)
    (h₂ : IsCoh S.X₂) : IsCoh S.X₃ where
  isQC := .of_X₁_X₂ hS h₁ h₂.isQC
  finite U hU := by
    have := h₂.finite U hU
    exact Module.Finite.of_surjective (appLin S.g U) (h₁.app_surjective hS hU)

omit [IsLocallyNoetherian X] in
theorem IsCoh.of_X₁_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsCoh S.X₁)
    (h₃ : IsCoh S.X₃) : IsCoh S.X₂ where
  isQC := .of_X₁_X₃ hS h₁.isQC h₃.isQC
  finite U hU := by
    have := h₁.finite U hU
    have := h₃.finite U hU
    have hk : LinearMap.ker (appLin S.g U) = LinearMap.range (appLin S.f U) := by
      ext s
      constructor
      · exact Scheme.Modules.exists_app_eq_of_shortExact hS U s
      · rintro ⟨t, rfl⟩
        exact app_comp_eq_zero S U t
    have : Module.Finite Γ(X, U) (LinearMap.ker (appLin S.g U)) := by
      rw [hk]; infer_instance
    have : Module.Finite Γ(X, U) (Γ(S.X₂, U) ⧸ LinearMap.ker (appLin S.g U)) :=
      Module.Finite.equiv ((appLin S.g U).quotKerEquivOfSurjective
        (h₁.isQC.app_surjective hS hU)).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (appLin S.g U))

theorem IsCoh.kernel (hF : IsCoh F) (hG : IsQC G) : IsCoh (kernel φ) :=
  .of_mono (kernel.ι φ) (hF.isQC.kernel φ hG) hF

omit [IsLocallyNoetherian X] in
theorem IsCoh.image (hF : IsCoh F) (hG : IsQC G) : IsCoh (Abelian.image φ) :=
  .of_X₁_X₂ (Abelian.kernelImageSES_shortExact φ) (hF.isQC.kernel φ hG) hF

omit [IsLocallyNoetherian X] in
theorem IsCoh.cokernel (hF : IsQC F) (hG : IsCoh G) : IsCoh (cokernel φ) :=
  .of_X₁_X₂ (ShortComplex.kernelSequence_shortExact (cokernel.π φ)) (hF.image φ hG.isQC) hG

end Coherent

/-! ### The structure sheaf -/

theorem isQC_structureModule : IsQC (structureModule X) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · have := hU.isLocalization_basicOpen f
    obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
      Γ(X, X.basicOpen f) (show Γ(X, U) from s)).1 hs
    exact ⟨n, h⟩
  · have := hU.isLocalization_basicOpen f
    obtain ⟨⟨s, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers f)
      (show Γ(X, X.basicOpen f) from t)
    refine ⟨n, s, ?_⟩
    rw [← ro_pow]
    exact h.symm.trans (mul_comm _ _)

theorem isCoh_structureModule : IsCoh (structureModule X) where
  isQC := isQC_structureModule
  finite U _ := inferInstanceAs (Module.Finite Γ(X, U) Γ(X, U))

/-! ### Direct images -/

section DirectImage

variable {X' : Scheme.{u}} (π : X' ⟶ X)

-- The direct image of a quasi-coherent sheaf along a morphism for which the preimages of affine
-- open subsets are affine is quasi-coherent.
private theorem IsQC.pushforward {F : X'.Modules} (hF : IsQC F) [IsAffineHom π] :
    IsQC ((Scheme.Modules.pushforward π).obj F) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    obtain ⟨n, hn⟩ := hF.tors' hU' (π.app U f) s
      (rs_eq_zero_of_eq F (V := π ⁻¹ᵁ X.basicOpen f) (π.preimage_mono (X.basicOpen_le f)) _
        (π.preimage_basicOpen f).symm s hs)
    refine ⟨n, ?_⟩
    change π.app U (f ^ n) • (show Γ(F, π ⁻¹ᵁ U) from s) = 0
    rw [map_pow]
    exact hn
  · have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
    have e : π ⁻¹ᵁ X.basicOpen f = X'.basicOpen (π.app U f) := π.preimage_basicOpen f
    obtain ⟨n, s, hs⟩ := hF.ext' hU' (π.app U f) (rs F e.ge (show Γ(F, π ⁻¹ᵁ X.basicOpen f) from t))
    refine ⟨n, s, ?_⟩
    have h := congrArg (rs F e.le) hs
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro] at h
    refine h.trans ?_
    change _ = π.app _ (ro (X.basicOpen_le f) f ^ n) • (show Γ(F, π ⁻¹ᵁ X.basicOpen f) from t)
    rw [map_pow]
    congr 2
    exact (ConcreteCategory.congr_hom (π.naturality (homOfLE (X.basicOpen_le f)).op) f).symm

theorem IsCoh.pushforward {F : X'.Modules} (hF : IsCoh F) [IsClosedImmersion π] :
    IsCoh ((Scheme.Modules.pushforward π).obj F) where
  isQC := hF.isQC.pushforward π
  finite U hU := by
    obtain ⟨t, ht⟩ := (hF.finite _ (hU.preimage π)).fg_top
    let T : Finset Γ((Scheme.Modules.pushforward π).obj F, U) := t
    have key (x : Γ(F, π ⁻¹ᵁ U)) (hx : x ∈ Submodule.span Γ(X', π ⁻¹ᵁ U)
        (t : Set Γ(F, π ⁻¹ᵁ U))) :
        (show Γ((Scheme.Modules.pushforward π).obj F, U) from x) ∈
          Submodule.span Γ(X, U) (T : Set Γ((Scheme.Modules.pushforward π).obj F, U)) := by
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        obtain ⟨r, rfl⟩ := π.app_surjective U hU a
        exact Submodule.smul_mem _ r hx
    exact ⟨⟨T, top_le_iff.1 fun x _ ↦ key x (ht ▸ Submodule.mem_top)⟩⟩

end DirectImage

end MathlibExt.AlgebraicGeometry.ModulesCohomology
