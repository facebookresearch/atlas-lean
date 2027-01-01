/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlasqueModules
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator

/-!
# Cohomology of module sheaves over open sets, as Ext groups

The module sheaf `Zf U` represents the sections over an open subset `U` of a scheme (`secEquiv`),
and the groups `Extⁿ(Zf U, F)` play the role of the cohomology of `F` over `U`. They vanish in
positive degrees for flasque `F` (`acy_of_flq`), their classes of positive degree vanish locally
(`exists_res_eq_zero`), and their vanishing passes from an open subscheme to the scheme
(`van_image`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.SectionExt

open PullbackStalk FlasqueModules Abelian

noncomputable section

variable {X : Scheme.{u}}

instance instHasExtModules : HasExt.{u} X.Modules := hasExt_of_enoughInjectives.{u} _

/-- **Module sheaf representing sections.** For an open subset `U` of a scheme `X`, the sheaf of
`𝒪_X`-modules associated to the presheaf of modules that is free on the presheaf of sets represented
by `U`. Its morphisms to a module sheaf `F` are the sections of `F` over `U` (`secEquiv`). -/
def Zf (U : X.Opens) : X.Modules :=
  (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)).obj
    ((PresheafOfModules.free _).obj (yoneda.obj U))

/-- **Morphisms from `Zf U` are sections over `U`.** For an open subset `U` of a scheme `X` and a
module sheaf `F` on `X`, the bijection between the morphisms `Zf U ⟶ F` and the sections of `F` over
`U`. -/
def secEquiv (U : X.Opens) (F : X.Modules) : (Zf U ⟶ F) ≃ Γ(F, U) :=
  ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).homEquiv _ F).trans
    (PresheafOfModules.freeYonedaEquiv (M := F.val))

lemma secEquiv_comp {U : X.Opens} {F G : X.Modules} (f : Zf U ⟶ F) (g : F ⟶ G) :
    secEquiv U G (f ≫ g) = g.app U (secEquiv U F f) := by
  exact congrArg (PresheafOfModules.freeYonedaEquiv (M := G.val))
    ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 X.ringCatSheaf.obj)).homEquiv_naturality_right f g)

-- The tautological section.
def one (U : X.Opens) : Γ(Zf U, U) := secEquiv U _ (𝟙 _)

lemma secEquiv_eq {U : X.Opens} {F : X.Modules} (f : Zf U ⟶ F) :
    secEquiv U F f = f.app U (one U) := by
  rw [one, ← secEquiv_comp, Category.id_comp]

lemma secEquiv_add {U : X.Opens} {F : X.Modules} (f g : Zf U ⟶ F) :
    secEquiv U F (f + g) = secEquiv U F f + secEquiv U F g := by
  rw [secEquiv_eq, secEquiv_eq, secEquiv_eq]
  rfl

-- The restriction map.
def resZ {V U : X.Opens} (i : V ≤ U) : Zf V ⟶ Zf U :=
  (secEquiv V _).symm ((Zf U).presheaf.map (homOfLE i).op (one U))

lemma secEquiv_resZ {V U : X.Opens} (i : V ≤ U) {F : X.Modules} (f : Zf U ⟶ F) :
    secEquiv V F (resZ i ≫ f) = F.presheaf.map (homOfLE i).op (secEquiv U F f) := by
  rw [secEquiv_comp, resZ, Equiv.apply_symm_apply, secEquiv_eq]
  exact congr($(f.mapPresheaf.naturality (homOfLE i).op) (one U))

/-- **Vanishing of cohomology over an open subset.** For an open subset `U` of a scheme, a module
sheaf `F` and a natural number `n`, the statement that every class in `Extⁿ(Zf U, F)` is zero, where
`Zf U` is the module sheaf representing sections over `U`. -/
def Van (n : ℕ) (U : X.Opens) (F : X.Modules) : Prop := ∀ x : Ext (Zf U) F n, x = 0

/-- **Module sheaves acyclic over an open subset.** The module sheaves `F` on a scheme `X` such that
every class in `Extⁿ(Zf U, F)` is zero for every `n ≥ 1`, where `Zf U` is the module sheaf
representing sections over the open subset `U`. -/
def acy (U : X.Opens) : ObjectProperty X.Modules := fun F => ∀ n, 1 ≤ n → Van n U F

lemma surjective_of_van {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens}
    (h : Van 1 U S.X₁) : Function.Surjective (S.g.app U) := by
  intro s
  let φ : Zf U ⟶ S.X₃ := (secEquiv U _).symm s
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (Zf U) hS (Ext.mk₀ φ) (zero_add 1) (h _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  have h1 := (Ext.mk₀_bijective _ _).1 hx
  refine ⟨secEquiv U _ ψ, ?_⟩
  rw [← secEquiv_comp, h1]
  exact Equiv.apply_symm_apply _ _

lemma exists_shift {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens} {n : ℕ}
    (h : Van (n + 1) U S.X₂) (x : Ext (Zf U) S.X₁ (n + 1)) :
    ∃ y : Ext (Zf U) S.X₃ n, y.comp hS.extClass rfl = x :=
  Ext.covariant_sequence_exact₁ (Zf U) hS x (h _) rfl

lemma van_of_shift {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens} {n : ℕ}
    (h : Van (n + 2) U S.X₂) (h' : Van (n + 1) U S.X₃) : Van (n + 2) U S.X₁ := by
  intro x
  obtain ⟨y, rfl⟩ := exists_shift hS h x
  rw [h' y, Ext.zero_comp]

lemma van_one {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens}
    (h : Van 1 U S.X₂) (h' : Function.Surjective (S.g.app U)) : Van 1 U S.X₁ := by
  intro x
  obtain ⟨y, rfl⟩ := exists_shift hS h x
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  obtain ⟨t, ht⟩ := h' (secEquiv U _ φ)
  have h1 : φ = (secEquiv U _).symm t ≫ S.g := by
    apply (secEquiv U _).injective
    rw [secEquiv_comp, Equiv.apply_symm_apply, ht]
  rw [h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

lemma van_quot {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens} {n : ℕ}
    (h : Van n U S.X₂) (h' : Van (n + 1) U S.X₁) : Van n U S.X₃ := by
  intro x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ (Zf U) hS x rfl (h' _)
  rw [h y, Ext.zero_comp]

lemma van_injective (n : ℕ) (U : X.Opens) (I : X.Modules) [Injective I] : Van (n + 1) U I :=
  fun x => Ext.eq_zero_of_injective x

-- An embedding into an injective module, as a short exact sequence.
def injSC (F : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

lemma injSC_shortExact (F : X.Modules) : (injSC F).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono (Injective.ι F))
  epi_g := by dsimp [injSC]; infer_instance

instance instInjectiveInjSC (F : X.Modules) : Injective (injSC F).X₂ :=
  inferInstanceAs (Injective (Injective.under F))

/-- **Flasque module sheaves are acyclic.** A flasque module sheaf on a scheme is acyclic (`acy`)
over every open subset. -/
lemma acy_of_flq (U : X.Opens) (F : X.Modules) (hF : flq X F) : acy U F := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction n generalizing F with
  | zero =>
    exact van_one (injSC_shortExact F) (van_injective 0 U (injSC F).X₂)
      (app_surjective (injSC_shortExact F) hF U)
  | succ n ih =>
    exact van_of_shift (injSC_shortExact F) (van_injective (n + 1) U (injSC F).X₂)
      (ih _ (flq_quot (injSC_shortExact F) hF (flq_of_injective _)) (by omega))

/-- **Cohomology classes vanish locally.** Let `U` be an open subset of a scheme, `F` a module sheaf
and `x` a class in `Extⁿ⁺¹(Zf U, F)`. Every point of `U` has an open neighbourhood `V` in `U` such
that the pullback of `x` to `Extⁿ⁺¹(Zf V, F)` is zero. -/
lemma exists_res_eq_zero {U : X.Opens} {F : X.Modules} {n : ℕ} (x : Ext (Zf U) F (n + 1)) (z : X)
    (hz : z ∈ U) : ∃ (V : X.Opens) (i : V ≤ U), z ∈ V ∧
      (Ext.mk₀ (resZ i)).comp x (zero_add _) = 0 := by
  induction n generalizing F with
  | zero =>
    change Ext (Zf U) (injSC F).X₁ (0 + 1) at x
    obtain ⟨y, rfl⟩ := exists_shift (injSC_shortExact F) (van_injective 0 U (injSC F).X₂) x
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    have h1 : Epi (injSC F).g := (injSC_shortExact F).epi_g
    obtain ⟨V, i, hV, t, ht⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective _).1 h1 U
      (secEquiv U _ φ) z hz
    refine ⟨V, i, hV, ?_⟩
    have h2 : resZ i ≫ φ = (secEquiv V _).symm t ≫ (injSC F).g := by
      apply (secEquiv V _).injective
      rw [secEquiv_resZ, secEquiv_comp, Equiv.apply_symm_apply, ht]
    refine (Ext.comp_assoc (Ext.mk₀ (resZ i)) (Ext.mk₀ φ) (injSC_shortExact F).extClass
      (zero_add 0) (zero_add 1) (by omega)).symm.trans ?_
    rw [Ext.mk₀_comp_mk₀, h2, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, (injSC_shortExact F).comp_extClass, Ext.comp_zero]
    rfl
  | succ n ih =>
    change Ext (Zf U) (injSC F).X₁ (n + 1 + 1) at x
    obtain ⟨y, rfl⟩ := exists_shift (injSC_shortExact F) (van_injective (n + 1) U (injSC F).X₂) x
    obtain ⟨V, i, hV, h⟩ := ih y
    refine ⟨V, i, hV, ?_⟩
    refine (Ext.comp_assoc (Ext.mk₀ (resZ i)) y (injSC_shortExact F).extClass
      (zero_add _) rfl (by omega)).symm.trans ?_
    rw [h, Ext.zero_comp]
    rfl

section Cut

variable {Y : Scheme.{u}} (D : Y ⟶ X) [IsOpenImmersion D]

-- Restriction to an open subset followed by direct image.
def cut : X.Modules ⥤ X.Modules :=
  Scheme.Modules.restrictFunctor D ⋙ Scheme.Modules.pushforward D

-- The part of an open subset inside the image of `D`.
def cutO (U : X.Opens) : X.Opens := D ''ᵁ (D ⁻¹ᵁ U)

lemma cutO_le (U : X.Opens) : cutO D U ≤ U := D.image_preimage_le U

lemma cutO_eq (U : X.Opens) : cutO D U = D.opensRange ⊓ U :=
  Scheme.Hom.image_preimage_eq_opensRange_inf _ _

-- The restriction map to the cut-off module.
def cutUnit : 𝟭 X.Modules ⟶ cut D := (Scheme.Modules.restrictAdjunction D).unit

instance instPreservesFiniteLimitsRestrictFunctor :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor D) :=
  preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback D).symm

instance instPreservesFiniteLimitsCut : PreservesFiniteLimits (cut D) :=
  comp_preservesFiniteLimits _ _

instance instAdditiveCut : (cut D).Additive := Functor.additive_of_preserves_binary_products _

lemma injective_app_of_mono {F G : X.Modules} (φ : F ⟶ G) [Mono φ] (U : X.Opens) :
    Function.Injective (φ.app U) := by
  have h1 : Mono φ.mapPresheaf := inferInstanceAs (Mono ((Scheme.Modules.toPresheaf X).map φ))
  have : Mono (φ.mapPresheaf.app (op U)) := inferInstance
  exact ConcreteCategory.injective_of_mono_of_preservesPullback (φ.mapPresheaf.app (op U))

-- A class that vanishes on `D` maps to zero in the cohomology of the cut-off module.
theorem comp_cutUnit_eq_zero (B : Set X.Opens)
    (hB : ∀ (U : X.Opens) (z : X), z ∈ U → ∃ W ∈ B, z ∈ W ∧ W ≤ U) (n : ℕ) (F : X.Modules)
    (hyp : ∀ W ∈ B, ∀ q, 1 ≤ q → q ≤ n → Van q (cutO D W) F) (U : X.Opens)
    (x : Ext (Zf U) F (n + 1))
    (hx : (Ext.mk₀ (resZ (cutO_le D U))).comp x (zero_add _) = 0) :
    x.comp (Ext.mk₀ ((cutUnit D).app F)) (add_zero _) = 0 := by
  induction n generalizing F with
  | zero =>
    let S := injSC F
    have hS : S.ShortExact := injSC_shortExact F
    change Ext (Zf U) S.X₁ (0 + 1) at x
    obtain ⟨y, rfl⟩ := exists_shift hS (van_injective 0 U S.X₂) x
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    have hSf : Mono S.f := hS.mono_f
    have hm : Mono ((cut D).map S.f) := inferInstance
    let T : ShortComplex X.Modules := ShortComplex.mk ((cut D).map S.f)
      (cokernel.π ((cut D).map S.f)) (cokernel.condition _)
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := hm
        epi_g := by dsimp [T]; infer_instance }
    have hS3 : IsColimit (CokernelCofork.ofπ S.g S.zero) := hS.gIsCokernel
    let τ₃ : S.X₃ ⟶ T.X₃ := hS3.desc (CokernelCofork.ofπ ((cutUnit D).app S.X₂ ≫ T.g) (by
      have h1 : S.f ≫ (cutUnit D).app S.X₂ = (cutUnit D).app S.X₁ ≫ T.f :=
        (cutUnit D).naturality S.f
      rw [← Category.assoc, h1, Category.assoc, T.zero, comp_zero]))
    have hτ₃ : S.g ≫ τ₃ = (cutUnit D).app S.X₂ ≫ T.g := hS3.fac _ WalkingParallelPair.one
    let f : S ⟶ T :=
      { τ₁ := (cutUnit D).app S.X₁
        τ₂ := (cutUnit D).app S.X₂
        τ₃ := τ₃
        comm₁₂ := ((cutUnit D).naturality S.f).symm
        comm₂₃ := hτ₃.symm }
    let m : T.X₃ ⟶ (cut D).obj S.X₃ := cokernel.desc _ ((cut D).map S.g) (by
      rw [← Functor.map_comp, S.zero, Functor.map_zero])
    have hmono : Mono m := by
      have h1 : (S.map (cut D)).Exact :=
        hS.exact.map_of_mono_of_preservesKernel (cut D) hS.mono_f inferInstance
      exact h1.mono_cokernelDesc
    have hTm : T.g ≫ m = (cut D).map S.g := cokernel.π_desc _ _ _
    have hτm : τ₃ ≫ m = (cutUnit D).app S.X₃ := by
      have := hS.epi_g
      rw [← cancel_epi S.g, ← Category.assoc, hτ₃, Category.assoc, hTm]
      exact ((cutUnit D).naturality S.g).symm
    have h2 : (Ext.mk₀ (resZ (cutO_le D U) ≫ φ)).comp hS.extClass (zero_add 1) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
      exact hx
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ h2
    obtain ⟨ψ', rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    rw [Ext.mk₀_comp_mk₀] at hz
    have h3 := (Ext.mk₀_bijective _ _).1 hz
    let t : Γ(S.X₂, cutO D U) := secEquiv _ _ ψ'
    have ht : S.g.app _ t = S.X₃.presheaf.map (homOfLE (cutO_le D U)).op (secEquiv U _ φ) := by
      rw [← secEquiv_resZ, ← h3, secEquiv_comp]
    let ψ : Zf U ⟶ T.X₂ := (secEquiv U _).symm t
    have h4 : φ ≫ τ₃ = ψ ≫ T.g := by
      rw [← cancel_mono m, Category.assoc, Category.assoc, hTm, hτm]
      apply (secEquiv U _).injective
      rw [secEquiv_comp, secEquiv_comp]
      have h6 : secEquiv U T.X₂ ψ = t := Equiv.apply_symm_apply _ _
      refine Eq.trans ?_ (congrArg (((cut D).map S.g).app U) h6).symm
      exact ht.symm
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    have h5 := hS.extClass_naturality hT f
    refine (congrArg (fun a => (Ext.mk₀ φ).comp a (zero_add 1)) h5).trans ?_
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h4, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]
    rfl
  | succ n ih =>
    let S := injSC F
    have hS : S.ShortExact := injSC_shortExact F
    change Ext (Zf U) S.X₁ (n + 1 + 1) at x
    obtain ⟨y, rfl⟩ := exists_shift hS (van_injective (n + 1) U S.X₂) x
    have hT : (S.map (cut D)).ShortExact :=
      { exact := hS.exact.map_of_mono_of_preservesKernel (cut D) hS.mono_f inferInstance
        mono_f := by
          have := hS.mono_f
          exact inferInstanceAs (Mono ((cut D).map S.f))
        epi_g := by
          refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun V s z hz => ?_
          obtain ⟨W, hW, hzW, hWV⟩ := hB V z hz
          obtain ⟨t, ht⟩ := surjective_of_van hS (hyp W hW 1 le_rfl (by omega))
            (((cut D).obj S.X₃).presheaf.map (homOfLE hWV).op s)
          exact ⟨W, hWV, hzW, t, ht⟩ }
    let f : S ⟶ S.map (cut D) :=
      { τ₁ := (cutUnit D).app S.X₁
        τ₂ := (cutUnit D).app S.X₂
        τ₃ := (cutUnit D).app S.X₃
        comm₁₂ := ((cutUnit D).naturality S.f).symm
        comm₂₃ := ((cutUnit D).naturality S.g).symm }
    have h1 : ((Ext.mk₀ (resZ (cutO_le D U))).comp y (zero_add _)).comp hS.extClass rfl = 0 := by
      refine (Ext.comp_assoc _ y hS.extClass (zero_add _) rfl (by omega)).trans ?_
      exact hx
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ h1
    rw [van_injective n _ S.X₂ z, Ext.zero_comp] at hz
    have h2 := ih S.X₃ (fun W hW q hq hqn => van_quot hS (by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
      exact van_injective q _ S.X₂) (hyp W hW (q + 1) (by omega) (by omega))) y hz.symm
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun a => y.comp a rfl) (hS.extClass_naturality hT f)).trans ?_
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
    rw [h2, Ext.zero_comp]
    rfl

/-- **Cohomology over an open subscheme.** Let `j : Y ⟶ X` be an open immersion of schemes, `V` an
open subset of `Y` and `F` a module sheaf on `X`. If every class in `Extⁿ⁺¹(Zf V, F|_Y)` is zero,
then every class in `Extⁿ⁺¹(Zf (j V), F)` is zero. -/
theorem van_image {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (V : Y.Opens) (n : ℕ)
    (F : X.Modules) (h : Van (n + 1) V ((Scheme.Modules.restrictFunctor j).obj F)) :
    Van (n + 1) (j ''ᵁ V) F := by
  have hres : ∀ F : X.Modules, ((injSC F).map (Scheme.Modules.restrictFunctor j)).ShortExact :=
    fun F => (injSC_shortExact F).map_of_exact _
  have hflq : ∀ F : X.Modules, flq Y ((injSC F).map (Scheme.Modules.restrictFunctor j)).X₂ := by
    intro F U W i s
    exact flq_of_injective (injSC F).X₂ (Scheme.Hom.image_mono j i) s
  induction n generalizing F with
  | zero =>
    refine van_one (injSC_shortExact F) (van_injective 0 _ (injSC F).X₂) ?_
    exact surjective_of_van (hres F) h
  | succ n ih =>
    refine van_of_shift (injSC_shortExact F) (van_injective (n + 1) _ (injSC F).X₂) (ih _ ?_)
    exact van_quot (hres F) (acy_of_flq V _ (hflq F) (n + 1) (by omega)) h

end Cut

end

end MathlibExt.AlgebraicGeometry.SectionExt
