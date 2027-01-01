/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import Mathlib.Tactic

/-!
# Dévissage for coherent module sheaves

A property of the module sheaves on a separated noetherian scheme with the two out of three property
for short exact sequences holds for all coherent module sheaves as soon as, for every point `ξ`, it
holds for one coherent module sheaf of rank one on the closure of `ξ`.

## Main results

* `essImage_tilde_iff_isLocalizedModule`: quasi-coherence over an affine open subset in terms of the
  restriction maps to its principal open subsets.
* `coh_of_isFiniteType`: the sections of a quasi-coherent module sheaf of finite type over an affine
  open subset are finitely generated.
* `devissage`: the dévissage theorem.
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite

open FlasqueModules SectionExt AffineVanishing CoherentClosure

noncomputable section

public section Localization

variable {X : Scheme.{u}}

/-- Restriction of the sections of a module sheaf to a smaller open subset. -/
private abbrev res (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (s : Γ(F, U)) : Γ(F, V) :=
  F.presheaf.map (homOfLE h).op s

/-- Restriction of the functions to a smaller open subset. -/
private abbrev resO {V U : X.Opens} (h : V ≤ U) (r : Γ(X, U)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op r

private lemma res_res (F : X.Modules) {W V U : X.Opens} (h : V ≤ U) (k : W ≤ V) (s : Γ(F, U)) :
    res F k (res F h s) = res F (k.trans h) s :=
  (congr($(F.presheaf.map_comp (homOfLE h).op (homOfLE k).op) s)).symm

private lemma resO_resO {W V U : X.Opens} (h : V ≤ U) (k : W ≤ V) (s : Γ(X, U)) :
    resO k (resO h s) = resO (k.trans h) s :=
  (congr($(X.presheaf.map_comp (homOfLE h).op (homOfLE k).op) s)).symm

private lemma res_self (F : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(F, U)) : res F h s = s :=
  congr($(F.presheaf.map_id (op U)) s)

private lemma resO_self {U : X.Opens} (h : U ≤ U) (s : Γ(X, U)) : resO h s = s :=
  congr($(X.presheaf.map_id (op U)) s)

private lemma res_smul (F : X.Modules) {V U : X.Opens} (h : V ≤ U) (r : Γ(X, U)) (s : Γ(F, U)) :
    res F h (r • s) = resO h r • res F h s := F.map_smul _ _ _

/-- Every section over `U` that is zero on the principal open subset of `f` is killed by a power of
`f`, and every section over that subset, multiplied by some power of `f`, is the restriction of a
section over `U`. -/
private abbrev IsLocalizingAt (F : X.Modules) {U : X.Opens} (f : Γ(X, U)) : Prop :=
  (∀ s : Γ(F, U), res F (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n • s = 0) ∧
    ∀ t : Γ(F, X.basicOpen f), ∃ (n : ℕ) (s : Γ(F, U)),
      res F (X.basicOpen_le f) s = resO (X.basicOpen_le f) f ^ n • t

/-- The value at a point of the restriction of a function is the value of the function. -/
lemma evaluation_res {V U : X.Opens} (h : V ≤ U) {ξ : X} (hξ : ξ ∈ V) (r : Γ(X, U)) :
    X.evaluation V ξ hξ (X.presheaf.map (homOfLE h).op r) = X.evaluation U ξ (h hξ) r := by
  change X.residue ξ (X.presheaf.germ V ξ hξ (X.presheaf.map (homOfLE h).op r)) =
    X.residue ξ (X.presheaf.germ U ξ (h hξ) r)
  rw [X.presheaf.germ_res_apply]

private lemma isUnit_resO {U : X.Opens} (f : Γ(X, U)) : IsUnit (resO (X.basicOpen_le f) f) :=
  RingedSpace.isUnit_res_basicOpen _ f

/-- **Restriction to a principal open subset as a localization.** Let `F` be a module sheaf on a
scheme and `f` a function on an open subset `U`. The restriction map from the sections of `F` over
`U` to its sections over the principal open subset of `f` is the localization at the powers of `f`
if and only if every section over `U` whose restriction is zero is killed by a power of `f`, and
every section over the principal open subset becomes, after multiplication by a power of `f`, the
restriction of a section over `U`. -/
theorem isLocalizedModule_basicOpen_iff (F : X.Modules) {U : X.Opens} (f : Γ(X, U)) :
    IsLocalizedModule.Away f (F.val.map (homOfLE (X.basicOpen_le f)).op).hom ↔
      (∀ s : Γ(F, U), F.presheaf.map (homOfLE (X.basicOpen_le f)).op s = 0 →
        ∃ n : ℕ, f ^ n • s = 0) ∧
      ∀ t : Γ(F, X.basicOpen f), ∃ (n : ℕ) (s : Γ(F, U)),
        F.presheaf.map (homOfLE (X.basicOpen_le f)).op s =
          X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • t := by
  let ρ := (F.val.map (homOfLE (X.basicOpen_le f)).op).hom
  have h1 : ∀ (n : ℕ) (t : Γ(F, X.basicOpen f)),
      resO (X.basicOpen_le f) (f ^ n) • t = resO (X.basicOpen_le f) f ^ n • t := fun n t =>
    congrArg (· • t) (map_pow _ f n)
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun t => ?_⟩
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) ρ).1 hs
      exact ⟨n, hn⟩
    · obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hs⟩ := IsLocalizedModule.surj (.powers f) ρ t
      exact ⟨n, s, hs.symm.trans (h1 n t)⟩
  · rintro ⟨h2, h3⟩
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun t => ?_) h2
    · rw [Module.End.isUnit_iff]
      exact (isUnit_resO f).smul_bijective (β := Γ(F, X.basicOpen f))
    · obtain ⟨n, s, hs⟩ := h3 t
      exact ⟨n, s, (h1 n t).trans hs.symm⟩

private lemma smul_restrict {U : X.Opens} (hU : IsAffineOpen U) (F : X.Modules)
    (V : (Spec Γ(X, U)).Opens) (hV : hU.fromSpec ''ᵁ V ≤ U) (r : Γ(X, U))
    (x : Γ(F, hU.fromSpec ''ᵁ V)) :
    (show Γ(F, hU.fromSpec ''ᵁ V) from
      r • (show Γ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F, V) from x)) =
      resO hV r • x := by
  have h1 : (hU.fromSpec.appIso V).inv
      ((Spec Γ(X, U)).presheaf.map V.leTop.op ((Scheme.ΓSpecIso Γ(X, U)).inv r)) = resO hV r := by
    have h2 : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op ≫
        (hU.fromSpec.appIso V).inv = X.presheaf.map (homOfLE hV).op := by
      rw [← Category.assoc, Iso.comp_inv_eq, Scheme.Hom.appIso_hom']
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc,
        ← Functor.map_comp]
      rfl
    exact congr($h2 r)
  rw [← h1]
  rfl

private theorem essImage_tilde_iff_isLocalizingAt (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) :
    (tilde.functor Γ(X, U)).essImage ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) ↔
      ∀ f : Γ(X, U), IsLocalizingAt F f := by
  let M := (Scheme.Modules.restrictFunctor hU.fromSpec).obj F
  rw [← isIso_fromTildeΓ_iff, isIso_fromTildeΓ_iff_isLocalizing]
  refine forall_congr' fun f => ?_
  have hT : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let D : (Spec Γ(X, U)).Opens := PrimeSpectrum.basicOpen f
  have hB : hU.fromSpec ''ᵁ D = X.basicOpen f :=
    hU.fromSpec_image_basicOpen f
  have hDT : hU.fromSpec ''ᵁ D ≤ hU.fromSpec ''ᵁ ⊤ := hU.fromSpec.image_mono le_top
  let ρ := ((modulesSpecToSheaf.obj M).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom
  change IsLocalizedModule (.powers f) ρ ↔ _
  have hρ : ∀ x : Γ(F, hU.fromSpec ''ᵁ ⊤), (show Γ(F, hU.fromSpec ''ᵁ D)
      from ρ x) = res F hDT x := fun _ => rfl
  have hsT : ∀ (r : Γ(X, U)) (x : Γ(F, hU.fromSpec ''ᵁ ⊤)),
      (show Γ(F, hU.fromSpec ''ᵁ ⊤) from r • (show Γ(M, ⊤) from x)) = resO hT.le r • x :=
    smul_restrict hU F ⊤ hT.le
  have hsB : ∀ (r : Γ(X, U)) (x : Γ(F, hU.fromSpec ''ᵁ D)),
      (show Γ(F, hU.fromSpec ''ᵁ D) from r • (show Γ(M, D) from x)) =
          resO (show hU.fromSpec ''ᵁ D ≤ U from hB.le.trans (X.basicOpen_le f)) r • x :=
    smul_restrict hU F _ _
  constructor
  · intro h
    constructor
    · intro s hs
      replace hs : res F (X.basicOpen_le f) s = 0 := hs
      let s' : Γ(F, hU.fromSpec ''ᵁ ⊤) := res F hT.le s
      have h1 : ρ s' = 0 := by
        refine (hρ s').trans ?_
        rw [res_res, ← res_res F (X.basicOpen_le f) hB.le, hs]
        exact map_zero _
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) ρ).1 h1
      refine ⟨n, ?_⟩
      have h2 : resO hT.le (f ^ n) • s' = 0 := (hsT (f ^ n) s').symm.trans hn
      have h3 := congrArg (res F hT.ge) h2
      rw [res_smul, resO_resO, resO_self, res_res, res_self] at h3
      exact h3.trans (map_zero _)
    · intro t
      let t' : Γ(F, hU.fromSpec ''ᵁ D) := res F hB.le t
      obtain ⟨⟨(x : Γ(F, hU.fromSpec ''ᵁ ⊤)), ⟨_, n, rfl⟩⟩, hx⟩ :=
        IsLocalizedModule.surj (.powers f) ρ t'
      refine ⟨n, res F hT.ge x, ?_⟩
      have h2 : resO (hB.le.trans (X.basicOpen_le f)) (f ^ n) • t' =
          res F hDT x :=
        (hsB (f ^ n) t').symm.trans (hx.trans (hρ x))
      have h3 := congrArg (res F hB.ge) h2
      rw [res_smul, resO_resO, res_res, res_self, res_res] at h3
      change res F (X.basicOpen_le f) (res F hT.ge x) = resO (X.basicOpen_le f) f ^ n • t
      rw [res_res, ← h3]
      congr 1
      exact map_pow _ _ _
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      have h3 : IsUnit (algebraMap Γ(X, U) (Module.End Γ(X, U) Γ(M, D)) f) :=
        Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
      change IsUnit (algebraMap Γ(X, U) (Module.End Γ(X, U) Γ(M, D)) (f ^ n))
      rw [map_pow]
      exact h3.pow n
    · intro (y : Γ(F, hU.fromSpec ''ᵁ D))
      obtain ⟨n, s, hs⟩ := h2 (res F hB.ge y)
      refine ⟨⟨res F hT.le s, ⟨f ^ n, n, rfl⟩⟩, ?_⟩
      refine (hsB (f ^ n) y).trans ((hρ _).trans ?_).symm
      rw [res_res]
      have h3 := congrArg (res F hB.le) hs
      rw [res_res, res_smul, res_res, res_self] at h3
      rw [h3]
      have h6 : resO (X.basicOpen_le f) f ^ n = resO (X.basicOpen_le f) (f ^ n) :=
        (map_pow _ _ _).symm
      rw [h6, resO_resO]
    · intro (x₁ : Γ(F, hU.fromSpec ''ᵁ ⊤)) (x₂ : Γ(F, hU.fromSpec ''ᵁ ⊤)) h
      have h3 : res F (X.basicOpen_le f) (res F hT.ge (x₁ - x₂)) = 0 := by
        have h4 : res F hDT (x₁ - x₂) = 0 := by
          refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
          exact h
        have h5 := congrArg (res F hB.ge) h4
        rw [res_res] at h5
        rw [res_res]
        exact h5.trans (map_zero _)
      obtain ⟨n, hn⟩ := h1 _ h3
      refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
      have h4 := congrArg (res F hT.le) hn
      rw [res_smul, res_res, res_self] at h4
      have h5 : resO hT.le (f ^ n) • (x₁ - x₂) = 0 := h4.trans (map_zero _)
      rw [smul_sub, sub_eq_zero] at h5
      exact ((hsT (f ^ n) x₁).trans h5).trans (hsT (f ^ n) x₂).symm

/-- **Quasi-coherence over an affine open subset and localization.** The restriction of a module
sheaf to an affine open subset `U` is isomorphic to the sheaf associated to a module if and only if,
for every function `f` on `U`, the restriction of its sections from `U` to the principal open subset
of `f` is the localization at the powers of `f`. -/
theorem essImage_tilde_iff_isLocalizedModule (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    (tilde.functor Γ(X, U)).essImage ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) ↔
      ∀ f : Γ(X, U), IsLocalizedModule.Away f (F.val.map (homOfLE (X.basicOpen_le f)).op).hom :=
  (essImage_tilde_iff_isLocalizingAt F hU).trans
    (forall_congr' fun f => (isLocalizedModule_basicOpen_iff F f).symm)

end Localization

public section Sections

variable {X : Scheme.{u}}

/-- A short complex of module sheaves on a scheme is short exact if its first map is injective on
the sections over every open subset, every section over an open subset killed by the second map
comes from a section of the first term over that subset, and the second map is locally surjective on
sections. -/
lemma shortExact_of_sections {S : ShortComplex X.Modules}
    (h₁ : ∀ U, Function.Injective (S.f.app U))
    (h₂ : ∀ (U : X.Opens) (x : Γ(S.X₂, U)), S.g.app U x = 0 → ∃ y, S.f.app U y = x)
    (h₃ : ∀ (U : X.Opens) (s : Γ(S.X₃, U)) (z : X), z ∈ U → ∃ (V : X.Opens) (i : V ≤ U),
      z ∈ V ∧ ∃ t, S.g.app V t = S.X₃.presheaf.map (homOfLE i).op s) : S.ShortExact := by
  have hf : Mono S.f := mono_of_injective_app _ h₁
  have hg : Epi S.g := (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 h₃
  refine { exact := ?_, mono_f := hf, epi_g := hg }
  let l : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have hl : l ≫ kernel.ι S.g = S.f := kernel.lift_ι _ _ _
  have hiso : IsIso l := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab => h₁ U ?_, fun y => ?_⟩
    · have h4 := congrArg ((kernel.ι S.g).app U) hab
      have h5 : ∀ c, (kernel.ι S.g).app U (l.app U c) = S.f.app U c := fun c =>
        congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) hl) c)
      rwa [h5, h5] at h4
    · obtain ⟨x, hx⟩ := h₂ U ((kernel.ι S.g).app U y)
        congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) (kernel.condition S.g)) y)
      refine ⟨x, injective_app_of_mono (kernel.ι S.g) U ?_⟩
      rw [← hx]
      exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) hl) x)
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  exact inferInstanceAs (Epi l)

end Sections

public section Submodules

variable {X Y : Scheme.{u}}

private lemma app_res {F G : X.Modules} (φ : F ⟶ G) {V U : X.Opens} (i : V ≤ U) (s : Γ(F, U)) :
    φ.app V (res F i s) = res G i (φ.app U s) :=
  congr($(φ.mapPresheaf.naturality (homOfLE i).op) s)

private lemma res_eq_zero_iff_of_eq (F : X.Modules) {V U : X.Opens} (h : V = U) (s : Γ(F, U)) :
    res F h.le s = 0 ↔ s = 0 := by
  subst h
  rw [res_self]

/-- **Direct images of quasi-coherent module sheaves.** Let `π : Y ⟶ X` be a morphism of schemes
such that the preimage of every affine open subset of `X` is affine. The direct image under `π` of a
quasi-coherent module sheaf is quasi-coherent. -/
private theorem qc_pushforward (π : Y ⟶ X)
    (hπ : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (π ⁻¹ᵁ V)) {T : Y.Modules} (hT : QC T) :
    QC ((Scheme.Modules.pushforward π).obj T) := by
  intro V hV
  refine (essImage_tilde_iff_isLocalizingAt _ hV).2 fun f => ?_
  have h := (essImage_tilde_iff_isLocalizingAt T (hπ V hV)).1 (hT _ (hπ V hV)) (π.app V f)
  have hb : π ⁻¹ᵁ X.basicOpen f = Y.basicOpen (π.app V f) := Scheme.preimage_basicOpen π f
  constructor
  · intro s hs
    change Γ(T, π ⁻¹ᵁ V) at s
    have hs' : res T (π.preimage_mono (X.basicOpen_le f)) s = 0 := hs
    obtain ⟨n, hn⟩ := h.1 s (by
      have h1 := congrArg (res T hb.ge) hs'
      rw [res_res] at h1
      exact h1.trans (map_zero _))
    refine ⟨n, ?_⟩
    rw [← map_pow] at hn
    exact hn
  · intro t
    change Γ(T, π ⁻¹ᵁ X.basicOpen f) at t
    obtain ⟨n, s, hs⟩ := h.2 (res T hb.ge t)
    refine ⟨n, s, ?_⟩
    change res T (π.preimage_mono (X.basicOpen_le f)) s = _
    have h1 := congrArg (res T hb.le) hs
    rw [res_res, res_smul, res_res, res_self] at h1
    rw [h1, ← map_pow, ← map_pow]
    change _ = (π.app (X.basicOpen f) (resO (X.basicOpen_le f) f ^ n)) • t
    congr 1
    rw [← map_pow, resO_resO]
    exact congr($(π.naturality (homOfLE (X.basicOpen_le f)).op) (f ^ n)).symm

-- The kernel of a morphism between quasi-coherent module sheaves is quasi-coherent.
private lemma qc_kernel_of_qc {F G : X.Modules} (φ : F ⟶ G) (hF : QC F) (hG : QC G) :
    QC (Limits.kernel φ) := fun U hU =>
  (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) φ).symm
      (qc_kernel (hF U hU) (hG U hU) _)

-- A quasi-coherent submodule of a coherent module sheaf is coherent.
private lemma coh_of_mono [IsLocallyNoetherian X] {F' F : X.Modules} (i : F' ⟶ F) [Mono i]
    (hF' : QC F') (hF : Coh F) : Coh F' :=
  ⟨hF', fun U hU =>
    have := hF.2 U hU
    have := IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : X.affineOpens)
    Module.Finite.of_injective (appLin i U) (injective_app_of_mono i U)⟩

private lemma exists_kernel_iff {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (x : Γ(F, U)) :
    φ.app U x = 0 ↔ ∃ y, (kernel.ι φ).app U y = x := by
  constructor
  · intro h
    have h1 : (secEquiv U F).symm x ≫ φ = 0 := by
      apply (secEquiv U _).injective
      rw [secEquiv_comp, Equiv.apply_symm_apply, h, secEquiv_eq]
      rfl
    refine ⟨secEquiv U _ (kernel.lift φ _ h1), ?_⟩
    rw [← secEquiv_comp, kernel.lift_ι, Equiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) (kernel.condition φ)) y)

private lemma unit_mkQ_eq_zero_iff {R : CommRingCat.{u}} (A : ModuleCat.{u} R) (N : Submodule R A)
    (x : A) :
    ((tilde.adjunction (R := R)).unit.app (ModuleCat.of R (A ⧸ N))) (N.mkQ x) = 0 ↔ x ∈ N := by
  have hη : IsIso ((tilde.adjunction (R := R)).unit.app (ModuleCat.of R (A ⧸ N))) := inferInstance
  have h4 : Function.Injective ((tilde.adjunction (R := R)).unit.app (ModuleCat.of R (A ⧸ N))) :=
    (ConcreteCategory.bijective_of_isIso _).1
  constructor
  · intro h
    exact (Submodule.Quotient.mk_eq_zero N).1 (h4 (h.trans (map_zero _).symm))
  · intro h
    have h5 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).2 h
    rw [h5]
    exact map_zero _

private lemma map_inv_counit {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [IsIso ((tilde.adjunction (R := R)).counit.app M)] :
    moduleSpecΓFunctor.map (inv ((tilde.adjunction (R := R)).counit.app M)) =
      (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M) := by
  have h2 := (tilde.adjunction (R := R)).right_triangle_components M
  have h3 : IsIso (moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M)) :=
    inferInstance
  have h4 : moduleSpecΓFunctor.map (inv ((tilde.adjunction (R := R)).counit.app M)) ≫
      moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M) = 𝟙 _ := by
    refine (Functor.map_comp _ _ _).symm.trans ?_
    rw [IsIso.inv_hom_id]
    exact CategoryTheory.Functor.map_id _ _
  exact (cancel_mono (moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M))).1
    (h4.trans h2.symm)

/-- **Quotients of the sections over an affine open subset.** Let `M` be a quasi-coherent module
sheaf on the spectrum of a ring `R`, `A` an `R`-module identified with its global sections and `N` a
submodule of `A`. There is a morphism from `M` to a quasi-coherent module sheaf that kills exactly
the global sections in `N`. -/
private lemma exists_quotient_Spec {R : CommRingCat.{u}} (M : (Spec R).Modules) (hM : qc R M)
    (A : ModuleCat.{u} R) (e : A ≅ moduleSpecΓFunctor.obj M) (N : Submodule R A) :
    ∃ (T : (Spec R).Modules) (ψ : M ⟶ T), qc R T ∧
      ∀ x : A, moduleSpecΓFunctor.map ψ (e.hom x) = 0 ↔ x ∈ N := by
  have hiso : IsIso ((tilde.adjunction (R := R)).counit.app M) := isIso_fromTildeΓ_iff.2 hM
  let q : A ⟶ ModuleCat.of R (A ⧸ N) := ModuleCat.ofHom N.mkQ
  refine ⟨(tilde.functor R).obj (ModuleCat.of R (A ⧸ N)),
    inv ((tilde.adjunction (R := R)).counit.app M) ≫ (tilde.functor R).map (e.inv ≫ q),
    ⟨_, ⟨Iso.refl _⟩⟩, fun x => ?_⟩
  have h2 : e.hom ≫ moduleSpecΓFunctor.map
      (inv ((tilde.adjunction (R := R)).counit.app M) ≫ (tilde.functor R).map (e.inv ≫ q)) =
        q ≫ (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (A ⧸ N)) := by
    have h3 := (tilde.adjunction (R := R)).unit.naturality (e.inv ≫ q)
    have h4 : moduleSpecΓFunctor.map (inv ((tilde.adjunction (R := R)).counit.app M) ≫
        (tilde.functor R).map (e.inv ≫ q)) = (e.inv ≫ q) ≫
          (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (A ⧸ N)) := by
      refine (Functor.map_comp _ _ _).trans ?_
      rw [map_inv_counit]
      exact h3.symm
    rw [h4, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← unit_mkQ_eq_zero_iff A N x]
  exact Eq.congr_left congr($h2 x)

private lemma fromSpec_image_top {U : X.Opens} (hU : IsAffineOpen U) : hU.fromSpec ''ᵁ ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

/-- The sections over an affine open subset, as the global sections of the restriction. -/
private def sectionsEquiv (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(F, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F, ⊤) where
  toFun := fun s => res F (fromSpec_image_top hU).le s
  invFun := fun s => res F (fromSpec_image_top hU).ge (show Γ(F, hU.fromSpec ''ᵁ ⊤) from s)
  left_inv := fun s => by
    change res F (fromSpec_image_top hU).ge (res F (fromSpec_image_top hU).le s) = s
    rw [res_res, res_self]
  right_inv := fun s => by
    change res F (fromSpec_image_top hU).le
      (res F (fromSpec_image_top hU).ge (show Γ(F, hU.fromSpec ''ᵁ ⊤) from s)) = s
    rw [res_res, res_self]
  map_add' := fun a b => map_add _ _ _
  map_smul' := fun r s => by
    refine (res_smul F (fromSpec_image_top hU).le r s).trans ?_
    exact (smul_restrict hU F ⊤ (fromSpec_image_top hU).le r _).symm

/-- The sections over an affine open subset, as the global sections of the restriction. -/
private def sectionsIso (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    ModuleCat.of Γ(X, U) Γ(F, U) ≅
      moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) :=
  (sectionsEquiv F hU).toModuleIso

/-- **Coherent submodules with prescribed sections.** Let `F` be a coherent module sheaf on a
separated locally noetherian scheme, `U` an affine open subset and `N` a submodule of the sections
of `F` over `U`. There is a monomorphism from a coherent module sheaf to `F` whose image on the
sections over `U` is `N`. -/
private theorem exists_coh_mono_of_submodule [X.IsSeparated] [IsLocallyNoetherian X] {F : X.Modules}
    (hF : Coh F) {U : X.Opens} (hU : IsAffineOpen U) (N : Submodule Γ(X, U) Γ(F, U)) :
    ∃ (F' : X.Modules) (i : F' ⟶ F), Mono i ∧ Coh F' ∧
      ∀ x : Γ(F, U), x ∈ N ↔ ∃ y, i.app U y = x := by
  let π := hU.fromSpec
  have hpre : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (π ⁻¹ᵁ V) := by
    intro V hV
    have h1 : IsAffineOpen (cutO π V) := by
      rw [cutO_eq, hU.opensRange_fromSpec]; exact hU.inf hV
    exact (π.isAffineOpen_iff_of_isOpenImmersion).1 h1
  obtain ⟨T, ψ, hT, hψ⟩ := exists_quotient_Spec
    ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) (hF.1 U hU) _ (sectionsIso F hU) N
  have hTqc : QC T := (isQuasicoherent_iff T).1 ((qc_iff T).1 hT)
  let Ψ : F ⟶ (Scheme.Modules.pushforward π).obj T :=
    (cutUnit π).app F ≫ (Scheme.Modules.pushforward π).map ψ
  refine ⟨kernel Ψ, kernel.ι Ψ, inferInstance, coh_of_mono (kernel.ι Ψ)
      (qc_kernel_of_qc Ψ hF.1 (qc_pushforward π hpre hTqc)) hF,
    fun x => ?_⟩
  rw [← exists_kernel_iff, ← hψ]
  have hself : π ⁻¹ᵁ U = ⊤ := hU.fromSpec_preimage_self
  let x' : Γ((Scheme.Modules.restrictFunctor π).obj F, π ⁻¹ᵁ U) :=
    res F (cutO_le π U) x
  have h2 : moduleSpecΓFunctor.map ψ ((sectionsIso F hU).hom x) =
      ψ.app ⊤ (res ((Scheme.Modules.restrictFunctor π).obj F) hself.ge x') := by
    change ψ.app ⊤ (res F (fromSpec_image_top hU).le x) = ψ.app ⊤ _
    congr 1
    exact (res_res F (cutO_le π U) (π.image_mono hself.ge) x).symm
  rw [h2, app_res]
  exact res_eq_zero_iff_of_eq T hself.symm (ψ.app (π ⁻¹ᵁ U) x')

end Submodules

public section FiniteType

variable {X : Scheme.{u}}

/-- Two morphisms of module sheaves that agree on generating sections are equal. -/
private lemma eq_of_generatingSections {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {M N : SheafOfModules.{u} R}
    (σ : M.GeneratingSections) (f g : M ⟶ N)
    (h : ∀ i, SheafOfModules.sectionsMap f (σ.s i) = SheafOfModules.sectionsMap g (σ.s i)) :
    f = g := by
  have := σ.epi
  rw [← cancel_epi σ.π, SheafOfModules.freeHomEquiv_symm_comp,
    SheafOfModules.freeHomEquiv_symm_comp]
  congr 1
  exact funext h

/-- A quasi-coherent module sheaf on the spectrum of a ring that is generated by finitely many
sections has a finitely generated module of global sections. -/
private lemma finite_of_generatingSections {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (hM : qc R M) (σ : SheafOfModules.GeneratingSections (R := (Spec R).ringCatSheaf) M)
    (hσ : Finite σ.I) :
    Module.Finite R Γ(M, ⊤) := by
  let t : σ.I → Γ(M, ⊤) := fun i => (σ.s i).val (op ⊤)
  let N : Submodule R Γ(M, ⊤) := Submodule.span R (Set.range t)
  obtain ⟨T, ψ, -, hψ⟩ := exists_quotient_Spec M hM (ModuleCat.of R Γ(M, ⊤)) (Iso.refl _) N
  have hψ' : ∀ x : Γ(M, ⊤), ψ.app ⊤ x = 0 ↔ x ∈ N := hψ
  have h0 : ψ = (0 : M ⟶ T) := by
    refine eq_of_generatingSections (R := (Spec R).ringCatSheaf) σ ψ (0 : M ⟶ T) fun i => ?_
    refine PresheafOfModules.sections_ext _ _ fun V => ?_
    have h1 : (σ.s i).val V = res M le_top (t i) := (PresheafOfModules.sections_property (σ.s i)
      (homOfLE (le_top : V.unop ≤ ⊤)).op).symm
    change ψ.app V.unop ((σ.s i).val V) = 0
    rw [h1, app_res, (hψ' (t i)).2 (Submodule.subset_span ⟨i, rfl⟩)]
    exact map_zero _
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine (hψ' x).1 ?_
    rw [h0]
    rfl
  exact Module.finite_def.2 (hN ▸ Submodule.fg_span (Set.finite_range t))

set_option backward.isDefEq.respectTransparency false in
/-- Around every point, a quasi-coherent module sheaf of finite type has a finitely generated module
of sections over some affine open subset. -/
private lemma exists_affine_finite (M : X.Modules) (hM : QC M)
    (hf : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M) (z : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ z ∈ U ∧ Module.Finite Γ(X, U) Γ(M, U) := by
  obtain ⟨σ, hσ⟩ := hf.exists_localGeneratorsData
  have hcov := σ.coversTop
  rw [Opens.coversTop_iff] at hcov
  obtain ⟨i, hi⟩ : ∃ i, z ∈ σ.X i := Opens.mem_iSup.1 (hcov ▸ Opens.mem_top z)
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hUi⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open hi (σ.X i).2
  replace hU : IsAffineOpen U := hU
  refine ⟨U, hU, hzU, ?_⟩
  let O : X.Opens := σ.X i
  have hUO : U ≤ O := hUi
  let u : Spec Γ(X, U) ⟶ (O : Scheme.{u}) := hU.isoSpec.inv ≫ X.homOfLE hUO
  have hu : u ≫ O.ι = hU.fromSpec := by
    rw [Category.assoc, X.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι]
  have hc : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor u) := inferInstance
  let G := (Scheme.Modules.overEquiv O).functor ⋙ Scheme.Modules.restrictFunctor u
  let iso : SheafOfModules.overFunctor X.ringCatSheaf O ⋙ G ≅
      Scheme.Modules.restrictFunctor hU.fromSpec :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫ Scheme.Modules.restrictFunctorCongr hu
  let τ := ((σ.generators i).map G (Scheme.Modules.restrictUnitIso _).symm).ofEpi (iso.app M).hom
  have hτ : Finite τ.I := (hσ.isFiniteType i).finite
  have h1 := finite_of_generatingSections ((Scheme.Modules.restrictFunctor hU.fromSpec).obj M)
    (hM U hU) τ hτ
  exact Module.Finite.equiv (sectionsEquiv M hU).symm

/-- A quasi-coherent module sheaf whose sections over the members of a basis of neighbourhoods are
finitely generated has finitely generated sections over every affine open subset. -/
private lemma finite_of_locally {M : X.Modules} (hM : QC M) {U : X.Opens} (hU : IsAffineOpen U)
    (h : ∀ z ∈ U, ∃ g : Γ(X, U), z ∈ X.basicOpen g ∧
      Module.Finite Γ(X, X.basicOpen g) Γ(M, X.basicOpen g)) : Module.Finite Γ(X, U) Γ(M, U) := by
  classical
  have hloc := (essImage_tilde_iff_isLocalizingAt M hU).1 (hM U hU)
  have h1 : ∀ z : U, ∃ g : Γ(X, U), (z : X) ∈ X.basicOpen g ∧ ∃ S : Finset Γ(M, U),
      ∀ x : Γ(M, X.basicOpen g), x ∈ Submodule.span Γ(X, X.basicOpen g)
        (res M (X.basicOpen_le g) '' S) := by
    intro z
    obtain ⟨g, hzg, hfin⟩ := h z z.2
    obtain ⟨S, hS⟩ := hfin.fg_top
    choose n y hy using fun x : Γ(M, X.basicOpen g) => (hloc g).2 x
    refine ⟨g, hzg, S.image y, fun x => ?_⟩
    have hx : x ∈ Submodule.span Γ(X, X.basicOpen g) (S : Set Γ(M, X.basicOpen g)) := by
      rw [hS]; trivial
    refine Submodule.span_le.2 (fun s hs => ?_) hx
    obtain ⟨v, hv⟩ := ((isUnit_resO g).pow (n s)).exists_left_inv
    have h2 : s = v • res M (X.basicOpen_le g) (y s) := by
      rw [hy, smul_smul, hv, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y s, Finset.mem_coe.2
      (Finset.mem_image_of_mem y hs), rfl⟩)
  choose g hzg S hS using h1
  obtain ⟨t, ht⟩ := hU.isCompact.elim_finite_subcover
    (fun z : U => (X.basicOpen (g z) : Set X)) (fun z => (X.basicOpen (g z)).isOpen)
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzg ⟨z, hz⟩⟩)
  let N : Submodule Γ(X, U) Γ(M, U) := Submodule.span Γ(X, U) (t.biUnion S : Finset Γ(M, U))
  refine Module.finite_def.2 ⟨t.biUnion S, eq_top_iff.2 fun x _ => ?_⟩
  let I : Ideal Γ(X, U) := N.colon {x}
  suffices hI : I = ⊤ by
    have h2 : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    have h3 := Submodule.mem_colon_singleton.1 h2
    rwa [one_smul] at h3
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let p : PrimeSpectrum Γ(X, U) := ⟨m, hm.isPrime⟩
  have hpU : hU.fromSpec p ∈ U := by
    have : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨z, hz, hpz⟩ := Set.mem_iUnion₂.1 (ht hpU)
  have hgm : g z ∉ m := by
    have h2 : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g z) := hpz
    rw [hU.fromSpec_preimage_basicOpen] at h2
    exact h2
  have key : ∀ y ∈ Submodule.span Γ(X, X.basicOpen (g z)) (res M (X.basicOpen_le (g z)) '' (S z)),
      ∃ (n : ℕ) (w : Γ(M, U)), w ∈ N ∧
        res M (X.basicOpen_le (g z)) w = resO (X.basicOpen_le (g z)) (g z) ^ n • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨0, w, Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z, hz, hw⟩)), by
        rw [pow_zero, one_smul]⟩
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by rw [smul_zero]; exact map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, w, hw, hwa⟩ := ha
      obtain ⟨n', w', hw', hwb⟩ := hb
      refine ⟨n + n', g z ^ n' • w + g z ^ n • w', N.add_mem (N.smul_mem _ hw) (N.smul_mem _ hw'),
        ?_⟩
      refine (map_add _ _ _).trans ?_
      change res M _ (g z ^ n' • w) + res M _ (g z ^ n • w') = _
      have h2 : ∀ k : ℕ, resO (X.basicOpen_le (g z)) (g z ^ k) =
          resO (X.basicOpen_le (g z)) (g z) ^ k := fun k => map_pow _ _ _
      rw [res_smul, res_smul, hwa, hwb, h2, h2, smul_smul, smul_smul, smul_add, ← pow_add,
        ← pow_add, add_comm n' n]
    | smul r a _ ha =>
      obtain ⟨n, w, hw, hwa⟩ := ha
      have hL := hU.isLocalization_basicOpen (g z)
      obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (g z)) r
      have hb' : r * resO (X.basicOpen_le (g z)) (g z) ^ k = resO (X.basicOpen_le (g z)) b := by
        rw [← map_pow]; exact hb
      refine ⟨n + k, b • w, N.smul_mem _ hw, ?_⟩
      rw [res_smul, hwa, ← hb', smul_smul, smul_smul]
      congr 1
      ring
  obtain ⟨n, w, hw, hwx⟩ := key _ (hS z (res M (X.basicOpen_le (g z)) x))
  obtain ⟨n', hn'⟩ := (hloc (g z)).1 (w - g z ^ n • x) (by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine hwx.trans ?_
    refine Eq.trans ?_ (res_smul M _ _ _).symm
    congr 1
    exact (map_pow _ _ _).symm)
  have h3 : g z ^ (n' + n) ∈ I := by
    refine Submodule.mem_colon_singleton.2 ?_
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hn'
    rw [← hn']
    exact N.smul_mem _ hw
  exact hgm (hm.isPrime.mem_of_pow_mem _ (hIm h3))

/-- **Quasi-coherent module sheaves of finite type over affine open subsets.** Let `M` be a
quasi-coherent module sheaf of finite type on a scheme. Over every affine open subset, `M` is
isomorphic to the sheaf associated to a module and its sections form a finitely generated module. If
the scheme is locally noetherian, `M` is therefore coherent. -/
theorem coh_of_isFiniteType (M : X.Modules) [hf : M.IsFiniteType] [hq : M.IsQuasicoherent] :
    Coh M := by
  have hM : QC M := (isQuasicoherent_iff M).1 hq
  refine ⟨hM, fun U hU => finite_of_locally hM hU fun z hz => ?_⟩
  obtain ⟨V, hV, hzV, hfin⟩ := exists_affine_finite M hM hf z
  obtain ⟨f, g, hfg, hzf⟩ := exists_basicOpen_le_affine_inter hU hV z ⟨hz, hzV⟩
  refine ⟨f, hzf, ?_⟩
  have h1 : Module.Finite Γ(X, X.basicOpen g) Γ(M, X.basicOpen g) := by
    obtain ⟨S, hS⟩ := hfin.fg_top
    classical
    have key : ∀ y ∈ Submodule.span Γ(X, V) (S : Set Γ(M, V)), res M (X.basicOpen_le g) y ∈
        Submodule.span Γ(X, X.basicOpen g) (S.image (res M (X.basicOpen_le g)) :
          Set Γ(M, X.basicOpen g)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
      | zero =>
        have h4 : res M (X.basicOpen_le g) 0 = 0 := map_zero _
        rw [h4]; exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        have h4 : res M (X.basicOpen_le g) (a + b) =
            res M (X.basicOpen_le g) a + res M (X.basicOpen_le g) b := map_add _ _ _
        rw [h4]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [res_smul]; exact Submodule.smul_mem _ _ ha
    refine Module.finite_def.2 ⟨S.image (res M (X.basicOpen_le g)), eq_top_iff.2 fun x _ => ?_⟩
    obtain ⟨n, y, hy⟩ := ((essImage_tilde_iff_isLocalizingAt M hV).1 (hM V hV) g).2 x
    obtain ⟨v, hv⟩ := ((isUnit_resO g).pow n).exists_left_inv
    have h2 : x = v • res M (X.basicOpen_le g) y := by rw [hy, smul_smul, hv, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (key y (by rw [hS]; trivial))
  have h2 : ∀ W : X.Opens, W = X.basicOpen g → Module.Finite Γ(X, W) Γ(M, W) := by
    rintro _ rfl; exact h1
  exact h2 _ hfg

end FiniteType

public section Devissage

variable {X : Scheme.{u}}

/-- The restriction of the module sheaf `F` to the open subset `V` is zero. -/
private def VanOn (F : X.Modules) (V : X.Opens) : Prop := ∀ W ≤ V, ∀ s : Γ(F, W), s = 0

private lemma eq_zero_of_locally (F : X.Modules) {W : X.Opens} (s : Γ(F, W))
    (h : ∀ z ∈ W, ∃ (V : X.Opens) (i : V ≤ W), z ∈ V ∧ res F i s = 0) : s = 0 := by
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) W _ _ ?_
  intro z hz
  obtain ⟨V, i, hzV, hs⟩ := h z hz
  have h1 := F.presheaf.germ_res_apply (homOfLE i) z hzV s
  refine h1.symm.trans ?_
  refine (congrArg _ hs).trans ?_
  exact (map_zero _).trans (map_zero _).symm

namespace VanOn

private lemma of_mono {F F' : X.Modules} (i : F' ⟶ F) [Mono i] {V : X.Opens} (h : VanOn F V) :
    VanOn F' V := fun W hW _ =>
  injective_app_of_mono i W ((h W hW _).trans (map_zero _).symm)

private lemma of_epi {F F' : X.Modules} (φ : F ⟶ F') [hφ : Epi φ] {V : X.Opens} (h : VanOn F V) :
    VanOn F' V := fun W hW s => by
  refine eq_zero_of_locally F' s fun z hz => ?_
  obtain ⟨T, i, hzT, t, ht⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective _).1 hφ W s z hz
  refine ⟨T, i, hzT, ?_⟩
  refine ht.symm.trans ?_
  rw [h T (i.trans hW) t]
  exact map_zero _

private lemma mid {S : ShortComplex X.Modules} (hS : S.ShortExact) {V : X.Opens} (h₁ : VanOn S.X₁ V)
    (h₃ : VanOn S.X₃ V) : VanOn S.X₂ V := fun W hW s => by
  obtain ⟨y, hy⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS _ s (h₃ W hW _)
  rw [← hy, h₁ W hW y]
  exact map_zero _

private lemma sup {F : X.Modules} {V V' : X.Opens} (h : VanOn F V) (h' : VanOn F V') :
    VanOn F (V ⊔ V') := fun W hW s => by
  refine eq_zero_of_locally F s fun z hz => ?_
  rcases hW hz with hz' | hz'
  · exact ⟨W ⊓ V, inf_le_left, ⟨hz, hz'⟩, h _ inf_le_right _⟩
  · exact ⟨W ⊓ V', inf_le_left, ⟨hz, hz'⟩, h' _ inf_le_right _⟩

private lemma bot (F : X.Modules) : VanOn F ⊥ := fun _ hW s =>
  eq_zero_of_locally F s fun _ hz => (hW hz).elim

private lemma isZero {F : X.Modules} (h : VanOn F ⊤) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext W s
  exact (h W le_top s).trans (h W le_top _).symm

end VanOn

private lemma smul_eq_zero_of_isUnit (F : X.Modules) {U : X.Opens} {f : Γ(X, U)} (hf : IsUnit f)
    {s : Γ(F, U)} (h : f • s = 0) : s = 0 := by
  obtain ⟨g, hg⟩ := hf.exists_left_inv
  rw [← one_smul Γ(X, U) s, ← hg, mul_smul, h, smul_zero]

/-- A quasi-coherent module sheaf without nonzero sections over an affine open subset vanishes on
that subset. -/
private lemma vanOn_of_affine {F : X.Modules} (hF : QC F) {U : X.Opens} (hU : IsAffineOpen U)
    (h : ∀ s : Γ(F, U), s = 0) : VanOn F U := fun W hW s => by
  refine eq_zero_of_locally F s fun z hz => ?_
  obtain ⟨f, hfW, hzf⟩ := hU.exists_basicOpen_le ⟨z, hz⟩ (hW hz)
  refine ⟨X.basicOpen f, hfW, hzf, ?_⟩
  obtain ⟨n, t, ht⟩ := ((essImage_tilde_iff_isLocalizingAt F hU).1 (hF U hU) f).2 (res F hfW s)
  refine smul_eq_zero_of_isUnit F ((isUnit_resO f).pow n) ?_
  rw [← ht, h t]
  exact map_zero _

/-- **The two out of three property.** A property of module sheaves on a scheme that holds for the
zero objects and, in every short exact sequence of module sheaves, holds for each term as soon as it
holds for the two others. -/
structure TwoOfThree (P : X.Modules → Prop) : Prop where
  /-- The property holds for the zero objects. -/
  zero : ∀ F, IsZero F → P F
  /-- In a short exact sequence, it holds for the first term if it holds for the two others. -/
  left : ∀ S : ShortComplex X.Modules, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁
  /-- In a short exact sequence, it holds for the middle term if it holds for the two others. -/
  mid : ∀ S : ShortComplex X.Modules, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂
  /-- In a short exact sequence, it holds for the third term if it holds for the two others. -/
  right : ∀ S : ShortComplex X.Modules, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃

/-- The sequence of the image and the cokernel of a morphism. -/
private def imageSC {F G : X.Modules} (φ : F ⟶ G) : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _)

private lemma imageSC_shortExact {F G : X.Modules} (φ : F ⟶ G) : (imageSC φ).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := by dsimp [imageSC]; exact equalizer.ι_mono
  epi_g := by dsimp [imageSC]; infer_instance

/-- The sequence of the kernel and the image of a morphism. -/
private def kernelSC {F G : X.Modules} (φ : F ⟶ G) : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι φ) (kernel.lift (cokernel.π φ) φ (cokernel.condition φ)) (by
    have h1 : Mono (kernel.ι (cokernel.π φ)) := equalizer.ι_mono
    rw [← cancel_mono (kernel.ι (cokernel.π φ)), Category.assoc, kernel.lift_ι, kernel.condition,
      zero_comp])

private lemma kernelSC_shortExact {F G : X.Modules} (φ : F ⟶ G) : (kernelSC φ).ShortExact := by
  have h1 : Epi (kernel.lift (cokernel.π φ) φ (cokernel.condition φ)) :=
    inferInstanceAs (Epi (Abelian.factorThruImage φ))
  refine shortExact_of_sections (fun U => injective_app_of_mono (kernel.ι φ) U) (fun U x hx => ?_)
    ((Scheme.Modules.Hom.epi_iff_locallySurjective _).1 h1)
  refine (exists_kernel_iff φ U x).1 ?_
  have h2 : φ = kernel.lift (cokernel.π φ) φ (cokernel.condition φ) ≫ kernel.ι (cokernel.π φ) :=
    (kernel.lift_ι _ _ _).symm
  have h3 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) h2) x)
  refine h3.trans ?_
  refine (congrArg ((kernel.ι (cokernel.π φ)).app U) hx).trans ?_
  exact map_zero _

namespace TwoOfThree

variable {P : X.Modules → Prop} (hP : TwoOfThree P)
include hP

private lemma of_hom {F G : X.Modules} (φ : F ⟶ G) (h₁ : P (kernel φ)) (h₂ : P (cokernel φ)) :
    P F ↔ P G := by
  constructor
  · intro h
    exact hP.mid _ (imageSC_shortExact φ) (hP.right _ (kernelSC_shortExact φ) h₁ h) h₂
  · intro h
    exact hP.mid _ (kernelSC_shortExact φ) h₁ (hP.left _ (imageSC_shortExact φ) h h₂)

end TwoOfThree

/-- Let `F` and `G` be quasi-coherent module sheaves with finitely generated sections over the
affine open subsets. Every section over an affine open subset of the cokernel of a morphism from `F`
to `G` is the image of a section of `G`. -/
private lemma cokernel_app_surjective {F G : X.Modules} (φ : F ⟶ G) (hF : Coh F) (hG : Coh G)
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Surjective ((cokernel.π φ).app U) := by
  have h1 := hF.cokernel φ hG
  have h2 : QC (kernel (cokernel.π φ)) := qc_kernel_of_qc (cokernel.π φ) hG.1 h1.1
  exact surjective_of_van (imageSC_shortExact φ)
    (acy_of_isAffineOpen _ h2.isQuasicoherent hU 1 le_rfl)

private lemma cokernel_app_eq_zero_iff {F G : X.Modules} (φ : F ⟶ G) [Mono φ] {U : X.Opens}
    (x : Γ(G, U)) : (cokernel.π φ).app U x = 0 ↔ ∃ y, φ.app U y = x := by
  have hS : (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := inferInstance
      epi_g := inferInstance }
  constructor
  · exact Scheme.Modules.exists_app_eq_of_shortExact hS _ x
  · rintro ⟨y, rfl⟩
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) (cokernel.condition φ)) y)

-- The sections of `F` over `D` form a cyclic module whose generator is killed exactly by the
-- functions vanishing at `ξ`.
private def Cyc (F : X.Modules) (ξ : X) (D : X.Opens) (h : ξ ∈ D) : Prop :=
  ∃ s : Γ(F, D), (∀ x : Γ(F, D), ∃ r : Γ(X, D), x = r • s) ∧
    ∀ r : Γ(X, D), r • s = 0 ↔ X.evaluation D ξ h r = 0

/-- In a nonempty closed subset of a sober noetherian space there is a point without proper
generizations. -/
private lemma exists_maximal_generization {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    [T0Space T] [QuasiSober T] {Z : Set T} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ ξ ∈ Z, ∀ y ∈ Z, y ⤳ ξ → y = ξ := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  obtain ⟨z, t₀, ht₀, -⟩ := hne
  obtain ⟨t, ht⟩ := hSf.exists_maximal ⟨t₀, ht₀⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (hSi t ht.1) (hSc t ht.1)
  have hξt : ξ ∈ t := hξ.mem
  refine ⟨ξ, ⟨t, ht.1, hξt⟩, ?_⟩
  rintro y ⟨t', ht', hy⟩ hyξ
  have h1 : t ⊆ t' := by
    rw [← hξ.def, (hSc t' ht').closure_subset_iff, Set.singleton_subset_iff]
    exact (hSc t' ht').stableUnderSpecialization hyξ hy
  have h2 : y ∈ closure {ξ} := by
    rw [hξ.def]
    exact ht.2 ht' h1 hy
  exact (hyξ.antisymm (specializes_iff_mem_closure.2 h2)).eq

section Comparison

variable [X.IsSeparated] [IsLocallyNoetherian X] {P : X.Modules → Prop} (hP : TwoOfThree P)
include hP

omit [X.IsSeparated] in
/-- The property passes between coherent module sheaves joined by a morphism that is bijective on
the sections over an affine open subset, if it holds for the coherent module sheaves that vanish
there and on a given open subset on which both vanish. -/
private lemma iff_of_bijective {F G : X.Modules} (hF : Coh F) (hG : Coh G) {V D : X.Opens}
    (hD : IsAffineOpen D) (hFV : VanOn F V) (hGV : VanOn G V)
    (hPV : ∀ K, Coh K → VanOn K (V ⊔ D) → P K) (φ : F ⟶ G)
    (h : Function.Bijective (φ.app D)) : P F ↔ P G := by
  have hm : Mono (kernel.ι φ) := equalizer.ι_mono
  refine hP.of_hom φ (hPV _ (hF.kernel φ hG) ?_) (hPV _ (hF.cokernel φ hG) ?_)
  · refine (hFV.of_mono (kernel.ι φ)).sup (vanOn_of_affine (hF.kernel φ hG).1 hD fun s => ?_)
    refine injective_app_of_mono (kernel.ι φ) D (h.1 ?_)
    rw [map_zero, map_zero]
    exact (exists_kernel_iff φ D _).2 ⟨s, rfl⟩
  · refine (hGV.of_epi (cokernel.π φ)).sup (vanOn_of_affine (hF.cokernel φ hG).1 hD fun s => ?_)
    obtain ⟨x, rfl⟩ := cokernel_app_surjective φ hF hG hD s
    obtain ⟨y, rfl⟩ := h.2 x
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c D) (cokernel.condition φ)) y)

/-- **Comparison of two coherent module sheaves of rank one.** Let `F` and `G` be coherent module
sheaves that vanish on an open subset `V` and whose sections over an affine open neighbourhood `D`
of `ξ` are cyclic with the same annihilator, the functions vanishing at `ξ`. If the property holds
for the coherent module sheaves that vanish on `V` and `D`, then it holds for `F` if it holds for
`G`. -/
private theorem of_cyc {F G : X.Modules} (hF : Coh F) (hG : Coh G) {V D : X.Opens} {ξ : X}
    (hD : IsAffineOpen D) (hξ : ξ ∈ D) (hFV : VanOn F V) (hGV : VanOn G V)
    (hPV : ∀ K, Coh K → VanOn K (V ⊔ D) → P K) (hFc : Cyc F ξ D hξ) (hGc : Cyc G ξ D hξ)
    (h : P G) : P F := by
  let S : ShortComplex X.Modules := ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G) biprod.snd (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.mk (S := S) biprod.fst biprod.inr (by simp [S]) (by simp [S])
      (by simp [S])).shortExact
  have hB : Coh (F ⊞ G) := Coh.ext hS hF hG
  have hBV : VanOn (F ⊞ G) V := VanOn.mid hS hFV hGV
  obtain ⟨s, hs, hs'⟩ := hFc
  obtain ⟨t, ht, ht'⟩ := hGc
  let σ : Γ(F ⊞ G, D) := (biprod.inl : F ⟶ F ⊞ G).app D s + (biprod.inr : G ⟶ F ⊞ G).app D t
  have hfst : (biprod.fst : F ⊞ G ⟶ F).app D σ = s := by
    have h1 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c D)
      (biprod.inl_fst : (biprod.inl : F ⟶ F ⊞ G) ≫ biprod.fst = _)) s)
    have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c D)
      (biprod.inr_fst : (biprod.inr : G ⟶ F ⊞ G) ≫ biprod.fst = _)) t)
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    exact add_zero s
  have hsnd : (biprod.snd : F ⊞ G ⟶ G).app D σ = t := by
    have h1 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c D)
      (biprod.inl_snd : (biprod.inl : F ⟶ F ⊞ G) ≫ biprod.snd = _)) s)
    have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c D)
      (biprod.inr_snd : (biprod.inr : G ⟶ F ⊞ G) ≫ biprod.snd = _)) t)
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    exact zero_add t
  have hker : ∀ r : Γ(X, D), X.evaluation D ξ hξ r = 0 → r • σ = 0 := by
    intro r hr
    have h1 := (hs' r).2 hr
    have h2 := (ht' r).2 hr
    rw [smul_add, ← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul, h1, h2, map_zero,
      map_zero, add_zero]
  obtain ⟨H, i, hi, hH, hHi⟩ := exists_coh_mono_of_submodule hB hD (Submodule.span Γ(X, D) {σ})
  have hHV : VanOn H V := hBV.of_mono i
  have key : ∀ (K : X.Modules) (hK : Coh K) (hKV : VanOn K V) (q : F ⊞ G ⟶ K)
      (hq : ∀ x : Γ(K, D), ∃ r : Γ(X, D), x = r • q.app D σ)
      (hq' : ∀ r : Γ(X, D), r • q.app D σ = 0 ↔ X.evaluation D ξ hξ r = 0), P H ↔ P K := by
    intro K hK hKV q hq hq'
    refine iff_of_bijective hP hH hK hD hHV hKV hPV (i ≫ q) ⟨?_, fun x => ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((hHi (i.app D y)).2 ⟨y, rfl⟩)
      have h1 : r • q.app D σ = 0 := by
        rw [← Scheme.Modules.Hom.app_smul, hr]
        exact hy
      refine injective_app_of_mono i D ?_
      rw [← hr, hker r ((hq' r).1 h1), map_zero]
    · obtain ⟨r, rfl⟩ := hq x
      obtain ⟨y, hy⟩ := (hHi (r • σ)).1
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self σ))
      refine ⟨y, ?_⟩
      rw [← Scheme.Modules.Hom.app_smul, ← hy]
      rfl
  refine (key F hF hFV biprod.fst (by rw [hfst]; exact hs) (by rw [hfst]; exact hs')).1 ?_
  exact (key G hG hGV biprod.snd (by rw [hsnd]; exact ht) (by rw [hsnd]; exact ht')).2 h

end Comparison

/-- Restriction to principal open subsets of a module sheaf whose sections over an affine open
subset are the quotient by the ideal of the functions vanishing at `ξ`. -/
private lemma cyc_basicOpen {F : X.Modules} (hF : QC F) {U : X.Opens} (hU : IsAffineOpen U) {ξ : X}
    (hξ : ξ ∈ U) (p : Ideal Γ(X, U)) (e : Γ(F, U) ≃ₗ[Γ(X, U)] Γ(X, U) ⧸ p)
    (hp : ∀ r, r ∈ p ↔ X.evaluation U ξ hξ r = 0) (g : Γ(X, U)) (hg : ξ ∈ X.basicOpen g) :
    Cyc F ξ (X.basicOpen g) hg := by
  have hloc := (essImage_tilde_iff_isLocalizingAt F hU).1 (hF U hU) g
  have hL := hU.isLocalization_basicOpen g
  let s : Γ(F, U) := e.symm (Ideal.Quotient.mk p 1)
  have hes : ∀ r : Γ(X, U), e (r • s) = Ideal.Quotient.mk p r := fun r => by
    rw [map_smul, LinearEquiv.apply_symm_apply, ← Ideal.Quotient.mk_eq_mk,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rfl
  have hs0 : ∀ r : Γ(X, U), r • s = 0 ↔ r ∈ p := fun r => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hes, LinearEquiv.map_eq_zero_iff]
  have hsg : ∀ x : Γ(F, U), ∃ r : Γ(X, U), x = r • s := fun x => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e x)
    exact ⟨r, e.injective ((hes r).trans hr).symm⟩
  have hu := isUnit_resO g
  have hgξ : X.evaluation U ξ hξ g ≠ 0 := (X.evaluation_ne_zero_iff_mem_basicOpen ξ hξ g).2 hg
  refine ⟨res F (X.basicOpen_le g) s, fun x => ?_, fun r => ?_⟩
  · obtain ⟨n, y, hy⟩ := hloc.2 x
    obtain ⟨r, rfl⟩ := hsg y
    obtain ⟨u, hu⟩ := (hu.pow n).exists_left_inv
    refine ⟨u * resO (X.basicOpen_le g) r, ?_⟩
    rw [mul_smul, ← res_smul, hy, smul_smul, hu, one_smul]
  · obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) r
    have hb' : r * resO (X.basicOpen_le g) g ^ m = resO (X.basicOpen_le g) b := by
      rw [← map_pow]; exact hb
    have h1 : resO (X.basicOpen_le g) g ^ m • (r • res F (X.basicOpen_le g) s) =
        res F (X.basicOpen_le g) (b • s) := by
      rw [smul_smul, mul_comm, hb', res_smul]
    have h2 : X.evaluation _ ξ hg r * X.evaluation U ξ hξ g ^ m = X.evaluation U ξ hξ b := by
      have h3 := congrArg (X.evaluation _ ξ hg) hb'
      rwa [map_mul, map_pow, evaluation_res (X.basicOpen_le g) hg,
        evaluation_res (X.basicOpen_le g) hg] at h3
    constructor
    · intro h
      rw [h, smul_zero] at h1
      obtain ⟨n, hn⟩ := hloc.1 _ h1.symm
      rw [smul_smul, hs0, hp, map_mul, map_pow] at hn
      have h4 := (mul_eq_zero.1 hn).resolve_left (pow_ne_zero n hgξ)
      rw [h4] at h2
      exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero m hgξ)
    · intro h
      rw [h, zero_mul] at h2
      rw [(hs0 b).2 ((hp b).2 h2.symm)] at h1
      exact smul_eq_zero_of_isUnit F (hu.pow m) (h1.trans (map_zero _))

/-- **Module sheaves of rank one on the closure of a point.** For a point `ξ` of a scheme, a
quasi-coherent module sheaf `G` whose sections over every affine open subset are finitely generated
(hence a coherent module sheaf, if the scheme is locally noetherian), that has no nonzero section
over the open subsets that do not contain `ξ`, and such that, over every sufficiently small affine
open neighbourhood `D` of `ξ`, the sections of `G` form a cyclic module with a generator killed
exactly by the functions on `D` that vanish at `ξ`. -/
structure IsRankOne (G : X.Modules) (ξ : X) : Prop where
  /-- The module sheaf is quasi-coherent, and its sections over every affine open subset are
  finitely generated. -/
  coh : Coh G
  /-- Every section over an open subset that does not contain `ξ` is zero. -/
  eq_zero : ∀ U : X.Opens, ξ ∉ U → ∀ s : Γ(G, U), s = 0
  /-- Over every affine open neighbourhood of `ξ` in some neighbourhood `D₀`, the sections are the
  multiples of one section, killed exactly by the functions that vanish at `ξ`. -/
  exists_generator : ∃ D₀ : X.Opens, ξ ∈ D₀ ∧ ∀ D ≤ D₀, IsAffineOpen D → ∀ h : ξ ∈ D,
    ∃ s : Γ(G, D), (∀ x : Γ(G, D), ∃ r : Γ(X, D), x = r • s) ∧
      ∀ r : Γ(X, D), r • s = 0 ↔ X.evaluation D ξ h r = 0

/-- **Dévissage.** Let `P` be a property of module sheaves on a separated noetherian scheme that
holds for zero objects and has the two out of three property for short exact sequences. If for every
point `ξ` there is a coherent module sheaf of rank one on the closure of `ξ` with the property `P`,
then `P` holds for every coherent module sheaf. -/
theorem devissage [X.IsSeparated] [IsNoetherian X] {P : X.Modules → Prop} (hP : TwoOfThree P)
    (hG : ∀ ξ : X, ∃ G : X.Modules, IsRankOne G ξ ∧ P G) (F : X.Modules) (hF : Coh F) : P F := by
  suffices h : ∀ (V : X.Opens) (F : X.Modules), Coh F → VanOn F V → P F from
    h ⊥ F hF (VanOn.bot F)
  have hwf : WellFoundedGT X.Opens := inferInstanceAs (NoetherianSpace X)
  intro V
  induction V using WellFoundedGT.induction with
  | ind V IH =>
  intro F hF hFV
  by_cases hV : V = ⊤
  · exact hP.zero F (hV ▸ hFV).isZero
  obtain ⟨ξ, hξV, hmax⟩ := exists_maximal_generization (T := X) (Z := (V : Set X)ᶜ)
    V.2.isClosed_compl (Set.nonempty_compl.2 fun h => hV (Opens.ext h))
  obtain ⟨_, ⟨U, hU, rfl⟩, hξ, -⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top ξ) isOpen_univ
  have hN : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hlt : ∀ D : X.Opens, ξ ∈ D → V < V ⊔ D := fun D hD =>
    lt_of_le_of_ne le_sup_left fun h => hξV (by
      have : ξ ∈ V ⊔ D := Or.inr hD
      rwa [← h] at this)
  have hIH : ∀ D : X.Opens, ξ ∈ D → ∀ K, Coh K → VanOn K (V ⊔ D) → P K := fun D hD =>
    IH _ (hlt D hD)
  suffices key : ∀ (N : Type u) [AddCommGroup N] [Module Γ(X, U) N] [Module.Finite Γ(X, U) N],
      ∀ F : X.Modules, Coh F → VanOn F V → Nonempty (Γ(F, U) ≃ₗ[Γ(X, U)] N) → P F by
    have := hF.2 U hU
    exact key Γ(F, U) F hF hFV ⟨LinearEquiv.refl _ _⟩
  intro N _ _ hNf
  induction hNf using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N =>
    rintro F hF hFV ⟨e⟩
    exact hIH U hξ F hF (hFV.sup (vanOn_of_affine hF.1 hU fun s =>
      e.injective (Subsingleton.elim _ _)))
  | quotient N p e' =>
    rintro F hF hFV ⟨e⟩
    replace e := e.trans e'
    let η : X := hU.fromSpec p
    have hηU : η ∈ U := by
      have : η ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hηg : ∀ g : Γ(X, U), η ∈ X.basicOpen g ↔ g ∉ p.asIdeal := fun g => by
      have h1 : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g ↔ g ∉ p.asIdeal := by
        rw [hU.fromSpec_preimage_basicOpen]; rfl
      exact h1
    have hkill : ∀ g ∈ p.asIdeal, ∀ x : Γ(F, U), g • x = 0 := fun g hg x => by
      apply e.injective
      rw [map_smul, map_zero]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e x)
      rw [← hr, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (p.asIdeal.mul_mem_right _ hg)
    by_cases hηξ : η ⤳ ξ
    · have hηV : η ∉ V := by
        intro hηV
        obtain ⟨g, hgV, hηg'⟩ := hU.exists_basicOpen_le ⟨η, hηV⟩ hηU
        let s : Γ(F, U) := e.symm (Ideal.Quotient.mk _ 1)
        have h1 : res F (X.basicOpen_le g) s = 0 := hFV _ hgV _
        obtain ⟨n, hn⟩ := ((essImage_tilde_iff_isLocalizingAt F hU).1 (hF.1 U hU) g).1 s h1
        have h2 := congrArg e hn
        rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, ← Ideal.Quotient.mk_eq_mk,
          ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h2
        have h3 := Ideal.Quotient.eq_zero_iff_mem.1 h2
        exact (hηg g).1 hηg' (p.2.mem_of_pow_mem n h3)
      have hηξ' : η = ξ := hmax η hηV hηξ
      have hp : ∀ r, r ∈ p.asIdeal ↔ X.evaluation U ξ hξ r = 0 := fun r => by
        rw [X.evaluation_eq_zero_iff_notMem_basicOpen, ← hηξ', hηg, not_not]
      obtain ⟨G, ⟨hGc, hGV, D₀, hξD₀, hD₀⟩, hGP⟩ := hG ξ
      obtain ⟨g, hgD, hξg⟩ := hU.exists_basicOpen_le ⟨ξ, hξD₀⟩ hξ
      exact of_cyc hP hF hGc (hU.basicOpen g) hξg hFV
        (fun T hT => hGV T fun h => hξV (hT h)) (hIH _ hξg)
        (cyc_basicOpen hF.1 hU hξ p.asIdeal e hp g hξg) (hD₀ _ hgD (hU.basicOpen g) hξg) hGP
    · obtain ⟨O, hO, hξO, hηO⟩ := not_specializes_iff_exists_open.1 hηξ
      obtain ⟨g, hgO, hξg⟩ := hU.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨ξ, hξO⟩ hξ
      have hgp : g ∈ p.asIdeal := by
        by_contra h
        exact hηO (hgO ((hηg g).2 h))
      refine hIH _ hξg F hF (hFV.sup (vanOn_of_affine hF.1 (hU.basicOpen g) fun t => ?_))
      obtain ⟨n, s, hs⟩ := ((essImage_tilde_iff_isLocalizingAt F hU).1 (hF.1 U hU) g).2 t
      refine smul_eq_zero_of_isUnit F ((isUnit_resO g).pow (n + 1)) ?_
      rw [pow_succ', mul_smul, ← hs, ← res_smul, hkill g hgp s]
      exact map_zero _
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    rintro F hF hFV ⟨e⟩
    obtain ⟨F', i, hi, hF', hN'⟩ :=
      exists_coh_mono_of_submodule hF hU ((LinearMap.range f).comap e.toLinearMap)
    have hF'' : Coh (cokernel i) := hF'.cokernel i hF
    have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := hi
        epi_g := inferInstance }
    refine hP.mid _ hS (h₁ F' hF' (hFV.of_mono i) ?_)
      (h₃ (cokernel i) hF'' (hFV.of_epi (cokernel.π i)) ?_)
    · have h4 : Function.Injective (e.toLinearMap ∘ₗ appLin i U) :=
        e.injective.comp (injective_app_of_mono i U)
      have h5 : LinearMap.range (e.toLinearMap ∘ₗ appLin i U) = LinearMap.range f := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact (hN' (i.app U x)).2 ⟨x, rfl⟩
        · intro hy
          obtain ⟨x, hx⟩ := (hN' (e.symm y)).1 (by
            rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
            exact hy)
          refine ⟨x, ?_⟩
          change e (i.app U x) = y
          rw [hx, LinearEquiv.apply_symm_apply]
      exact ⟨(LinearEquiv.ofInjective _ h4).trans
        ((LinearEquiv.ofEq _ _ h5).trans (LinearEquiv.ofInjective f hf).symm)⟩
    · have h4 : Function.Surjective (appLin (cokernel.π i) U) :=
        cokernel_app_surjective i hF' hF hU
      have h5 : Function.Surjective (g ∘ₗ e.toLinearMap) := hg.comp e.surjective
      have h6 : LinearMap.ker (appLin (cokernel.π i) U) = LinearMap.ker (g ∘ₗ e.toLinearMap) := by
        ext x
        rw [LinearMap.mem_ker, LinearMap.mem_ker]
        refine (cokernel_app_eq_zero_iff i x).trans ((hN' x).symm.trans ?_)
        exact (hfg (e x)).symm
      exact ⟨(LinearMap.quotKerEquivOfSurjective _ h4).symm.trans
        ((Submodule.quotEquivOfEq _ _ h6).trans (LinearMap.quotKerEquivOfSurjective _ h5))⟩

end Devissage

end

end MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite
