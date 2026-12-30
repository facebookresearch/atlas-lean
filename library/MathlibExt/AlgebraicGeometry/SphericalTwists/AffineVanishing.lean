/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Vanishing of the higher cohomology of quasi-coherent modules on affine opens

The higher cohomology of a quasi-coherent module sheaf vanishes on affine schemes (`van_top`) and
over affine open subsets of any scheme (`acy_of_isAffineOpen`). Cohomology over an open subset is
expressed by extension groups, as in `SectionExt`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.AffineVanishing

open PullbackStalk FlasqueModules SectionExt Abelian

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

section Spec

variable {R : CommRingCat.{u}}

-- Quasi-coherent modules on an affine scheme.
abbrev qc (R : CommRingCat.{u}) : ObjectProperty (Spec R).Modules := (tilde.functor R).essImage

lemma qc_iff (M : (Spec R).Modules) : qc R M ↔ M.IsQuasicoherent := by
  rw [qc, essImage_tilde]

lemma qc_cokernel {M N : (Spec R).Modules} (hM : qc R M) (hN : qc R N) (φ : M ⟶ N) :
    qc R (cokernel φ) := by
  obtain ⟨A, ⟨a⟩⟩ := hM
  obtain ⟨B, ⟨b⟩⟩ := hN
  obtain ⟨f, hf⟩ := (tilde.functor R).map_surjective (a.hom ≫ φ ≫ b.inv)
  refine ⟨cokernel f, ⟨PreservesCokernel.iso (tilde.functor R) f ≪≫
    cokernel.mapIso _ _ a b ?_⟩⟩
  rw [hf]
  simp

lemma qc_biproduct {ι : Type u} [Finite ι] (M : ι → (Spec R).Modules) (hM : ∀ i, qc R (M i)) :
    qc R (⨁ M) := by
  choose A a using hM
  have := Fintype.ofFinite ι
  have h1 := (tilde.functor R).preservesFiniteBiproductsOfAdditive
  have h2 : PreservesBiproduct A (tilde.functor R) := by
    have h3 : PreservesColimitsOfShape (Discrete ι) (tilde.functor R) := inferInstance
    exact preservesBiproduct_of_preservesCoproduct _
  exact ⟨⨁ A, ⟨(tilde.functor R).mapBiproduct A ≪≫
    biproduct.mapIso fun i => (a i).some⟩⟩

lemma qc_surjective {M N : (Spec R).Modules} (hM : qc R M) (hN : qc R N) (φ : M ⟶ N) [Epi φ] :
    Function.Surjective (φ.app ⊤) := by
  obtain ⟨A, ⟨a⟩⟩ := hM
  obtain ⟨B, ⟨b⟩⟩ := hN
  obtain ⟨f, hf⟩ := (tilde.functor R).map_surjective (a.hom ≫ φ ≫ b.inv)
  have h1 : Epi ((tilde.functor R).map f) := by rw [hf]; infer_instance
  have h2 : Epi f := (tilde.functor R).epi_of_epi_map h1
  have h3 : Epi (moduleSpecΓFunctor.map ((tilde.functor R).map f)) := by
    have h4 := (tilde.toTildeΓNatIso (R := R)).hom.naturality f
    have h5 : (tilde.functor R ⋙ moduleSpecΓFunctor).map f =
        inv (tilde.toTildeΓNatIso.hom.app A) ≫ f ≫ tilde.toTildeΓNatIso.hom.app B := by
      rw [IsIso.eq_inv_comp, ← h4]
      rfl
    change Epi ((tilde.functor R ⋙ moduleSpecΓFunctor).map f)
    rw [h5]
    infer_instance
  have h6 : Function.Surjective (((tilde.functor R).map f).app ⊤) :=
    (ModuleCat.epi_iff_surjective (moduleSpecΓFunctor.map ((tilde.functor R).map f))).1 h3
  intro s
  obtain ⟨t, ht⟩ := h6 (b.inv.app ⊤ s)
  refine ⟨a.hom.app ⊤ t, ?_⟩
  have h7 : a.hom ≫ φ = (tilde.functor R).map f ≫ b.hom := by rw [hf]; simp
  have h8 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) h7) t)
  refine h8.trans ?_
  refine (congrArg (b.hom.app ⊤) ht).trans ?_
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) b.inv_hom_id) s)

-- The open immersion of a basic open.
abbrev awayMap (f : R) : Spec (.of (Localization.Away f)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))

instance instIsOpenImmersionAwayMap (f : R) : IsOpenImmersion (awayMap f) := inferInstance

lemma opensRange_awayMap (f : R) : (awayMap f).opensRange = PrimeSpectrum.basicOpen f :=
  Scheme.Hom.opensRange_localizationAway f

lemma qc_cut (f : R) (M : (Spec R).Modules) (hM : qc R M) : qc R ((cut (awayMap f)).obj M) := by
  have h1 := (qc_iff M).1 hM
  let N : (Spec (.of (Localization.Away f))).Modules :=
    (Scheme.Modules.restrictFunctor (awayMap f)).obj M
  have h2 : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor (awayMap f) M
  have h3 : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).1 h2
  have h4 := isIso_fromTildeΓ_pushforward
    (CommRingCat.ofHom (algebraMap R (Localization.Away f))) N
  exact isIso_fromTildeΓ_iff.1 h4

-- The basic open subsets.
def basics (R : CommRingCat.{u}) : Set (Spec R).Opens :=
  Set.range fun f : R => (PrimeSpectrum.basicOpen f : (Spec R).Opens)

lemma basics_isBasis (U : (Spec R).Opens) (z : Spec R) (hz : z ∈ U) :
    ∃ W ∈ basics R, z ∈ W ∧ W ≤ U := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz U.2
  exact ⟨_, ⟨f, rfl⟩, hzf, hfU⟩

lemma resZ_comp {X : Scheme.{u}} {V U T : X.Opens} (i : V ≤ U) (j : U ≤ T) :
    resZ i ≫ resZ j = resZ (i.trans j) := by
  apply (secEquiv V _).injective
  rw [secEquiv_resZ, resZ, resZ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma res_eq_zero_of_le {X : Scheme.{u}} {V U T : X.Opens} (i : V ≤ U) (j : U ≤ T) (k : V ≤ T)
    {F : X.Modules} {n : ℕ} (x : Ext (Zf T) F n)
    (h : (Ext.mk₀ (resZ j)).comp x (zero_add _) = 0) :
    (Ext.mk₀ (resZ k)).comp x (zero_add _) = 0 := by
  have h1 : resZ k = resZ i ≫ resZ j := (resZ_comp i j).symm
  rw [h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

lemma mono_of_injective_app {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)
    (h : ∀ U, Function.Injective (φ.app U)) : Mono φ := by
  refine ⟨fun a b hab => ?_⟩
  ext U m
  apply h U
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) hab) m)

lemma basicOpen_eq_image (h : R) :
    (PrimeSpectrum.basicOpen h : (Spec R).Opens) = (awayMap h) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange, opensRange_awayMap]

/-- **Vanishing of cohomology on an affine scheme.** Let `R` be a commutative ring and `F` a module
sheaf on `Spec R` that is isomorphic to the sheaf associated to an `R`-module. Every class of
positive degree in `Ext(Zf ⊤, F)` is zero, where `Zf ⊤` is the module sheaf representing global
sections. -/
theorem van_top (n : ℕ) : ∀ (R : CommRingCat.{u}) (F : (Spec R).Modules), qc R F →
    Van (n + 1) (⊤ : (Spec R).Opens) F := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R F hF x
    have hvan : ∀ (h : R) (q : ℕ), 1 ≤ q → q ≤ n →
        Van q (PrimeSpectrum.basicOpen h : (Spec R).Opens) F := by
      intro h q hq hqn
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
      rw [basicOpen_eq_image]
      refine van_image (awayMap h) ⊤ q F (ih q (by omega) _ _ ((qc_iff _).2 ?_))
      have := (qc_iff F).1 hF
      exact Scheme.Modules.isQuasicoherent_restrictFunctor (awayMap h) F
    have hloc : ∀ z : Spec R, ∃ f : R, z ∈ (PrimeSpectrum.basicOpen f : (Spec R).Opens) ∧
        (Ext.mk₀ (resZ (le_top : (PrimeSpectrum.basicOpen f : (Spec R).Opens) ≤ ⊤))).comp x
          (zero_add _) = 0 := by
      intro z
      obtain ⟨V, i, hz, hV⟩ := exists_res_eq_zero x z trivial
      obtain ⟨_, ⟨f, rfl⟩, hzf, hfV⟩ := basics_isBasis V z hz
      exact ⟨f, hzf, res_eq_zero_of_le hfV i _ x hV⟩
    choose f hf hfx using hloc
    obtain ⟨t, ht⟩ := (isCompact_univ (X := Spec R)).elim_finite_subcover
      (fun z => (show Set (Spec R) from (PrimeSpectrum.basicOpen (f z)).carrier))
      (fun z => (PrimeSpectrum.basicOpen (f z)).isOpen)
      (fun z _ => Set.mem_iUnion.2 ⟨z, hf z⟩)
    let G : t → (Spec R).Modules := fun i => (cut (awayMap (f i))).obj F
    let φ : F ⟶ ⨁ G := biproduct.lift fun i => (cutUnit (awayMap (f i))).app F
    have hφπ : ∀ i, φ ≫ biproduct.π G i = (cutUnit (awayMap (f i))).app F := fun i =>
      biproduct.lift_π _ _
    have hφ : Mono φ := by
      refine mono_of_injective_app φ fun U => ?_
      rw [injective_iff_map_eq_zero]
      intro s hs
      refine TopCat.Presheaf.section_ext
        (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} (Spec R)) U _ _ ?_
      intro z hz
      obtain ⟨i, hi, hzi⟩ : ∃ i, ∃ (_ : i ∈ t), z ∈ (PrimeSpectrum.basicOpen (f i) :
          (Spec R).Opens) := by
        obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
        exact ⟨i, hi, hzi⟩
      have h1 : z ∈ cutO (awayMap (f i)) U := by
        rw [cutO_eq, opensRange_awayMap]
        exact ⟨hzi, hz⟩
      have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) (hφπ ⟨i, hi⟩)) s)
      have h3 : F.presheaf.map (homOfLE (cutO_le (awayMap (f i)) U)).op s = 0 := by
        refine h2.symm.trans ?_
        refine (congrArg ((biproduct.π G ⟨i, hi⟩).app U) hs).trans ?_
        exact map_zero _
      have h4 := F.presheaf.germ_res_apply (homOfLE (cutO_le (awayMap (f i)) U)) z h1 s
      refine h4.symm.trans ?_
      refine (congrArg _ h3).trans ?_
      exact (map_zero _).trans (map_zero _).symm
    have hx0 : x.comp (Ext.mk₀ φ) (add_zero _) = 0 := by
      have h1 : φ = ∑ i : t, ((cutUnit (awayMap (f i))).app F) ≫ biproduct.ι G i := by
        conv_lhs => rw [← Category.comp_id φ, ← biproduct.total, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, hφπ]
      rw [h1, Ext.mk₀_sum, Ext.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
      have h2 := comp_cutUnit_eq_zero (awayMap (f i)) (basics R) basics_isBasis n F (by
        rintro _ ⟨g, rfl⟩ q hq hqn
        have h3 : cutO (awayMap (f i)) (PrimeSpectrum.basicOpen g) =
            (PrimeSpectrum.basicOpen (f i * g) : (Spec R).Opens) := by
          refine (cutO_eq _ _).trans ?_
          rw [opensRange_awayMap]
          exact (PrimeSpectrum.basicOpen_mul (f i) g).symm
        rw [h3]
        exact hvan _ q hq hqn) ⊤ x (res_eq_zero_of_le (by
          rw [cutO_eq, opensRange_awayMap]
          exact inf_le_left) _ _ x (hfx i))
      rw [h2, Ext.zero_comp]
    let S : ShortComplex (Spec R).Modules :=
      ShortComplex.mk φ (cokernel.π φ) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := hφ
        epi_g := by dsimp [S]; infer_instance }
    have hG : qc R S.X₂ := qc_biproduct _ fun i => qc_cut _ F hF
    have hC : qc R S.X₃ := qc_cokernel hF hG φ
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (Zf ⊤) hS x hx0 rfl
    rw [← hy]
    obtain _ | n := n
    · obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      have := hS.epi_g
      obtain ⟨s, hs⟩ := qc_surjective hG hC S.g (secEquiv ⊤ _ ψ)
      have h1 : ψ = (secEquiv ⊤ _).symm s ≫ S.g := by
        apply (secEquiv ⊤ _).injective
        rw [secEquiv_comp, Equiv.apply_symm_apply, hs]
      rw [h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
    · rw [ih n (by omega) R S.X₃ hC y, Ext.zero_comp]

end Spec

/-- **Quasi-coherent modules are acyclic over affine open subsets.** Let `F` be a quasi-coherent
module sheaf on a scheme `X` and `U` an affine open subset of `X`. For every `n ≥ 1`, every class in
`Extⁿ(Zf U, F)` is zero, where `Zf U` is the module sheaf representing sections over `U`. -/
theorem acy_of_isAffineOpen {X : Scheme.{u}} (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) {U : X.Opens}
    (hU : IsAffineOpen U) : acy U F := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : U = hU.fromSpec ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  rw [h1]
  refine van_image hU.fromSpec ⊤ n F (van_top n _ _ ((qc_iff _).2 ?_))
  exact Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F

end

end MathlibExt.AlgebraicGeometry.AffineVanishing
