/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Flat.Localization

/-!
# Multiplicities of coherent sheaves at a point

For a point `η` of an affine open subset, `mult η F` is the length of the localization at `η` of the
sections of `F`, over the local ring at `η`.

* `mult_add`: the multiplicity is additive in short exact sequences of quasi-coherent sheaves.
* `mult_eq_zero`: it is zero for quasi-coherent sheaves supported in a closed subset without `η`.
* `mult_structureModule`: for the structure sheaf, it is the length of the local ring.
* `mult_closure`: for the structure sheaf of the reduced closure of `η`, it is one.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt
open CoherentClosure (appLin)
open scoped TensorProduct

universe u

variable {X : Scheme.{u}} {V : X.Opens}

/-! ### Multiplicities at a point -/

-- The local ring at a point of an open subset.
def St (η : V) : Type u := X.presheaf.stalk (η : X)

instance instCommRingSt (η : V) : CommRing (St η) :=
  inferInstanceAs (CommRing (X.presheaf.stalk (η : X)))

private instance instIsLocalRingSt (η : V) : IsLocalRing (St η) :=
  inferInstanceAs (IsLocalRing (X.presheaf.stalk (η : X)))

instance instAlgebraSt (η : V) : Algebra Γ(X, V) (St η) := X.presheaf.algebra_section_stalk η

variable (hV : IsAffineOpen V) (η : V)

private theorem isLocalization_St : IsLocalization.AtPrime (St η) (hV.primeIdealOf η).asIdeal :=
  hV.isLocalization_stalk η

/-- **Multiplicity of a sheaf of modules at a point.** Let `V` be an open subset of a scheme `X`,
`η` a point of `V` and `F` a sheaf of modules on `X`. The multiplicity of `F` at `η`, computed on
`V`, is the length, possibly infinite, over the local ring of `X` at `η` of the tensor product over
`Γ(X, V)` of this local ring with `Γ(F, V)`. -/
def mult (F : X.Modules) : ℕ∞ := Module.length (St η) (St η ⊗[Γ(X, V)] Γ(F, V))

theorem mult_structureModule :
    mult η (structureModule X) = Module.length (St η) (St η) :=
  (TensorProduct.AlgebraTensorModule.rid Γ(X, V) (St η) (St η)).length_eq

theorem mult_congr {F G : X.Modules} (e : F ≅ G) : mult η F = mult η G := by
  have e' : Γ(F, V) ≃ₗ[Γ(X, V)] Γ(G, V) := LinearEquiv.ofLinearMap (appLin e.hom V)
    (appLin e.inv V)
    (LinearMap.ext fun s ↦ congrArg (fun φ ↦ Scheme.Modules.Hom.app φ V s) e.inv_hom_id)
    (LinearMap.ext fun s ↦ congrArg (fun φ ↦ Scheme.Modules.Hom.app φ V s) e.hom_inv_id)
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (St η) (St η)) e').length_eq

include hV

/-- **Additivity of the multiplicity.** Let `V` be an affine open subset of a scheme `X`, `η` a
point of `V`, and `0 → F₁ → F₂ → F₃ → 0` a short exact sequence of sheaves of modules on `X` such
that the sections of `F₁` over affine open subsets localize as those of a quasi-coherent sheaf
(`IsQC`). Then the multiplicity (`mult`) of `F₂` at `η` is the sum of those of `F₁` and `F₃`. -/
theorem mult_add {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : IsQC S.X₁) :
    mult η S.X₂ = mult η S.X₁ + mult η S.X₃ := by
  have := isLocalization_St hV η
  have : Module.Flat Γ(X, V) (St η) :=
    IsLocalization.flat (St η) (hV.primeIdealOf η).asIdeal.primeCompl
  have := hS.mono_f
  have hex : Function.Exact (appLin S.f V) (appLin S.g V) := fun s ↦
    ⟨Scheme.Modules.exists_app_eq_of_shortExact hS V s,
      by rintro ⟨t, rfl⟩; exact app_comp_eq_zero S V t⟩
  refine Module.length_eq_add_of_exact ((appLin S.f V).baseChange (St η))
    ((appLin S.g V).baseChange (St η)) ?_ ?_ ?_
  · exact Module.Flat.lTensor_preserves_injective_linearMap (appLin S.f V)
      (injective_app_of_mono S.f V)
  · exact LinearMap.lTensor_surjective _ (h₁.app_surjective hS hV)
  · exact Module.Flat.lTensor_exact (St η) hex

theorem mult_eq_zero {F : X.Modules} (hF : IsQC F) {T : Set X} (hT : IsClosed T)
    (hFT : SuppIn F T) (hη : (η : X) ∉ T) : mult η F = 0 := by
  have hl := isLocalization_St hV η
  rw [mult, Module.length_eq_zero_iff]
  obtain ⟨b, hb, hxb⟩ := hV.exists_basicOpen_le
    (⟨η, η.2, hη⟩ : (V ⊓ ⟨Tᶜ, hT.isOpen_compl⟩ : X.Opens)) η.2
  have := hFT (X.basicOpen b) (Set.disjoint_left.2 fun y hy ↦ (hb hy).2)
  have hbp : b ∈ (hV.primeIdealOf η).asIdeal.primeCompl :=
    (hV.mem_basicOpen_iff_notMem_primeIdealOf η b).1 hxb
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul s m =>
    obtain ⟨n, hn⟩ := hF.tors' hV b m (Subsingleton.elim _ _)
    have hu : IsUnit (algebraMap Γ(X, V) (St η) (b ^ n)) :=
      IsLocalization.map_units (St η) (⟨b ^ n, pow_mem hbp n⟩ :
        (hV.primeIdealOf η).asIdeal.primeCompl)
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have h₁ : s = (b ^ n) • (s * v) := by
      rw [Algebra.smul_def, mul_left_comm, mul_comm _ v, hv, mul_one]
    rw [h₁, TensorProduct.smul_tmul, hn, TensorProduct.tmul_zero]

-- The multiplicity of a coherent sheaf at a point with a local ring of finite length is
-- finite.
theorem mult_ne_top {F : X.Modules} (hF : IsCoh F)
    (h : Module.length (St η) (St η) ≠ ⊤) : mult η F ≠ ⊤ := by
  have h₁ := isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 h)
  have : IsNoetherianRing (St η) := h₁.1
  have : IsArtinianRing (St η) := h₁.2
  have := hF.finite V hV
  exact Module.length_ne_top

omit hV in
theorem toPush_app_eq_zero_iff {Z : Scheme.{u}} [IsReduced Z] (i : Z ⟶ X) (U : X.Opens)
    (a : Γ(X, U)) : (toPush i).app U a = 0 ↔ Disjoint (X.basicOpen a : Set X) (Set.range i) := by
  rw [toPush_app]
  have h₁ : i.app U a = 0 ↔ Z.basicOpen (i.app U a) = ⊥ := (basicOpen_eq_bot_iff _).symm
  refine h₁.trans ?_
  rw [← i.preimage_basicOpen]
  constructor
  · rintro h
    refine Set.disjoint_left.2 ?_
    rintro _ hx ⟨z, rfl⟩
    have : z ∈ i ⁻¹ᵁ X.basicOpen a := hx
    rw [h] at this
    exact this
  · intro h
    refine eq_bot_iff.2 fun z hz ↦ ?_
    exact (Set.disjoint_left.1 h hz ⟨z, rfl⟩).elim

-- The structure sheaf of the reduced closure of a point has multiplicity one at this point.
theorem mult_closure {Z : Scheme.{u}} [IsReduced Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (hZ : Set.range i = closure {(η : X)}) :
    mult η ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 1 := by
  have hl := isLocalization_St hV η
  let p := (hV.primeIdealOf η).asIdeal
  let G := (Scheme.Modules.pushforward i).obj (structureModule Z)
  have hker (a : Γ(X, V)) : (toPush i).app V a = 0 ↔ a ∈ p := by
    rw [toPush_app_eq_zero_iff, hZ]
    have h₁ := hV.mem_basicOpen_iff_notMem_primeIdealOf η a
    have h₂ : a ∈ p ↔ (η : X) ∉ X.basicOpen a := by rw [h₁, not_not]
    rw [h₂]
    constructor
    · exact fun h hx ↦ Set.disjoint_left.1 h hx (subset_closure rfl)
    · intro h
      refine Set.disjoint_left.2 fun y hy hy' ↦ h ?_
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy' _ (X.basicOpen a).isOpen hy
      rwa [Set.mem_singleton_iff.1 hz'] at hz
  let e : Γ(G, V) := (toPush i).app V (1 : Γ(X, V))
  have he (a : Γ(X, V)) : (toPush i).app V a = a • e := by
    have h := (toPush i).app_smul (U := V) a (1 : Γ(X, V))
    refine Eq.trans ?_ h
    congr 1
    exact (mul_one a).symm
  let x : St η ⊗[Γ(X, V)] Γ(G, V) := 1 ⊗ₜ e
  have hx (a : Γ(X, V)) : algebraMap Γ(X, V) (St η) a • x = 1 ⊗ₜ (a • e) := by
    rw [algebraMap_smul]
    exact (TensorProduct.tmul_smul a (1 : St η) e).symm
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton (St η) _ x) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | tmul s m =>
      obtain ⟨a, ha⟩ := i.app_surjective V hV m
      have hm : m = a • e := by rw [← he, toPush_app]; exact ha.symm
      refine ⟨s * algebraMap Γ(X, V) (St η) a, ?_⟩
      rw [LinearMap.toSpanSingleton_apply, mul_smul, hx, ← hm, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
  have hx0 : x ≠ 0 := by
    intro h
    have : IsLocalizedModule p.primeCompl (TensorProduct.mk Γ(X, V) (St η) Γ(G, V) 1) :=
      (isLocalizedModule_iff_isBaseChange p.primeCompl (St η) _).2
        (TensorProduct.isBaseChange Γ(X, V) Γ(G, V) (St η))
    obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
      (TensorProduct.mk Γ(X, V) (St η) Γ(G, V) 1)).1 h
    exact b.2 ((hker b.1).1 ((he b.1).trans hb))
  have hk : LinearMap.ker (LinearMap.toSpanSingleton (St η) _ x) =
      IsLocalRing.maximalIdeal (St η) := by
    symm
    refine (IsLocalRing.maximalIdeal.isMaximal (St η)).eq_of_le ?_ ?_
    · intro h
      rw [Ideal.eq_top_iff_one, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        one_smul] at h
      exact hx0 h
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (St η), Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hx, ← he,
        (hker a).2 ha, TensorProduct.tmul_zero]
  rw [mult, Module.length_eq_one_iff]
  refine isSimpleModule_iff_quot_maximal.2 ⟨_, IsLocalRing.maximalIdeal.isMaximal (St η), ⟨?_⟩⟩
  exact ((LinearMap.toSpanSingleton (St η) _ x).quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)

omit hV in
-- Reduced closed subschemes with the same underlying set have isomorphic structure sheaves.
def pushIso {Z Z' : Scheme.{u}} [IsReduced Z] [IsReduced Z'] (i : Z ⟶ X) (i' : Z' ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion i'] (h : Set.range i = Set.range i') :
    (Scheme.Modules.pushforward i).obj (structureModule Z) ≅
      (Scheme.Modules.pushforward i').obj (structureModule Z') :=
  isoOfKer (toPush i) (toPush i') fun U _ a ↦ (toPush_app_eq_zero_iff i U a).trans
    (by rw [h]; exact (toPush_app_eq_zero_iff i' U a).symm)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
