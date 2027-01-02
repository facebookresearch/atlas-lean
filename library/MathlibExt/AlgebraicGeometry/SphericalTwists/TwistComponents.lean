/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.UnitComparison
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import MathlibExt.AlgebraicGeometry.SphericalTwists.Detection
public import MathlibExt.Algebra.Homology.DerivedCategory.TwistBaseChange
public import MathlibExt.AlgebraicGeometry.SphericalTwists

/-!
# Components of the evaluation twist

Linearity of the pullback and direct image of module sheaves over a field, the derived direct image
of a direct image along a section (`isIso_ζ_of_isGE`), and the morphisms from the module sheaves
representing sections over affine open subsets to the shifts of the structure sheaf (`test_zero`,
`test_span`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CategoryTheory.Pretriangulated DerivedCategory

universe u

namespace MathlibExt.AlgebraicGeometry.TwistComponents

open PullbackSections SectionExt FlatBaseChange SectionMap ProductBaseChange UnitComparison
  FlasqueModules CoherentClosure BoundedCoherent FourierMukai SchemeModuleLinear SphericalTwists
  Detection TwistTriangle DerivedAdjunction KernelFunctor Abelian ExtHomComparison

noncomputable section

attribute [local instance] HasDerivedCategory.standard

section Linear

variable {k : Type u} [Field k]

-- Scalars act through functions.
lemma smul_app (X : Over (Spec (.of k))) {F G : X.left.Modules} (c : k) (φ : F ⟶ G)
    (U : X.left.Opens) (m : Γ(F, U)) :
    letI := modulesLinear k X
    (c • φ).app U m = kMap X U c • φ.app U m := by
  let _ := modulesLinear k X
  have h1 : (c • φ).app U m = φ.app U (kMap X U c • m) := rfl
  rw [h1, Scheme.Modules.Hom.app_smul]

variable (X : Over (Spec (.of k))) {Y : Scheme.{u}} (q : Y ⟶ X.left)

-- The linear structure on modules over a scheme over `X`.
@[reducible]
def linY : Linear k Y.Modules := modulesLinear k (Over.mk (q ≫ X.hom))

lemma kMap_comp (U : X.left.Opens) (c : k) :
    kMap (Over.mk (q ≫ X.hom)) (q ⁻¹ᵁ U) c = q.app U (kMap X U c) := by
  have h1 : X.hom.appLE ⊤ U le_top ≫ q.appLE U (q ⁻¹ᵁ U) le_rfl =
      (q ≫ X.hom).appLE ⊤ (q ⁻¹ᵁ U) le_top := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have h2 : q.appLE U (q ⁻¹ᵁ U) le_rfl = q.app U := q.appLE_eq_app
  rw [h2] at h1
  exact congr($h1.symm ((Scheme.ΓSpecIso (.of k)).inv c))

lemma pushforward_linear :
    letI := linY X q
    letI := modulesLinear k X
    Functor.Linear k (Scheme.Modules.pushforward q) := by
  let _ := linY X q
  let _ := modulesLinear k X
  refine ⟨fun {F G} φ c => ?_⟩
  ext U m
  refine (smul_app (Over.mk (q ≫ X.hom)) c φ (q ⁻¹ᵁ U) m).trans ?_
  refine Eq.trans ?_ (smul_app X c ((Scheme.Modules.pushforward q).map φ) U m).symm
  rw [kMap_comp]
  rfl

lemma pullback_linear :
    letI := linY X q
    letI := modulesLinear k X
    Functor.Linear k (Scheme.Modules.pullback q) := by
  let _ := linY X q
  let _ := modulesLinear k X
  have h1 := pushforward_linear X q
  refine ⟨fun {F G} φ c => ?_⟩
  apply ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    (Scheme.Modules.pushforward q).map_smul, Linear.comp_smul]
  have h2 := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.naturality φ
  have h3 := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.naturality (c • φ)
  dsimp at h2 h3
  rw [← h2, ← h3, Linear.smul_comp]

end Linear

section Zeta

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X) [Flat q]
  [PreservesFiniteColimits (Scheme.Modules.pushforward s)]
  {RF : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules}
  (β : (Scheme.Modules.pushforward q).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))]

omit [Flat q] [PreservesFiniteColimits (Scheme.Modules.pushforward s)] in
lemma isIso_homEquiv_rmap (M : X.Modules) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
      ((rmap q s hs).app M)) := by
  rw [homEquiv_rmap]
  infer_instance

omit [Flat q] in
-- The direct image of a flasque module is acyclic.
lemma isAdapted_pushforward :
    RightDerivedKInjective.IsAdapted (Scheme.Modules.pushforward q) (flq Y) :=
  isAdapted _ fun S _ h => (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U t z hz =>
    ⟨U, le_rfl, hz, by
      obtain ⟨m, hm⟩ := h (q ⁻¹ᵁ U) t
      refine ⟨m, hm.trans ?_⟩
      exact (congr($(((Scheme.Modules.pushforward q).obj S.X₃).presheaf.map_id _) t)).symm⟩

/-- **Derived direct image of a direct image along a section.** Let `q : Y ⟶ X` be a flat morphism
of schemes, `s : X ⟶ Y` a section of it whose direct image preserves finite colimits, and `RF` a
right derived functor of `q_*`. If an object `M` of the derived category of module sheaves on `X`
has no homology below some degree, then the natural map `M ⟶ RF (s_* M)` (`TwistTriangle.ζ`) is an
isomorphism. -/
theorem isIso_ζ_of_isGE (M : DerivedCategory X.Modules) (m : ℤ) [M.IsGE m] :
    IsIso ((ζ (Scheme.Modules.pullbackPushforwardAdjunction q) (rmap q s hs) β).app M) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isGE m
  obtain ⟨J, j, _, hJ, hJm⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K m
  let e' : M ≅ DerivedCategory.Q.obj J := e ≪≫ asIso (DerivedCategory.Q.map j)
  have h1 : IsIso ((ζ (Scheme.Modules.pullbackPushforwardAdjunction q) (rmap q s hs) β).app
      (DerivedCategory.Q.obj J)) := by
    refine isIso_ζ_Q _ _ _ J (isIso_homEquiv_rmap q s hs) ?_
    have h2 : CochainComplex.IsStrictlyGE (((Scheme.Modules.pushforward s).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj J) m := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact (Scheme.Modules.pushforward s).map_isZero (J.isZero_of_isStrictlyGE m i hi)
    refine RightDerivedKInjective.isIso_unit_of_adapted (Scheme.Modules.pushforward q) β
      (isAdapted_pushforward q) (fun I hI => flq_of_injective I) _ m fun i => ?_
    intro U V hUV t
    exact flq_of_injective (J.X i) (s.preimage_mono hUV) t
  exact (NatTrans.isIso_app_iff_of_iso _ e').2 h1

end Zeta

section Test

-- Vanishing of extension groups in terms of shifted objects.
lemma single_shift_eq_zero {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {A B : C}
    (h : ∀ n : ℕ, 1 ≤ n → ∀ x : Ext A B n, x = 0) {i j : ℤ} (hij : i ≠ j)
    (t : ((singleFunctor C 0).obj A)⟦i⟧ ⟶ ((singleFunctor C 0).obj B)⟦j⟧) : t = 0 := by
  obtain hlt | hlt := lt_or_gt_of_ne hij
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    have hn1 : 1 ≤ n := by omega
    let e₁ := (shiftFunctorCompIsoId (DerivedCategory C) i (-i) (by omega)).app
      ((singleFunctor C 0).obj A)
    let e₂ := (shiftFunctorAdd' (DerivedCategory C) j (-i) (n : ℤ) (by omega)).app
      ((singleFunctor C 0).obj B)
    let y : (singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦(n : ℤ)⟧ :=
      e₁.inv ≫ t⟦-i⟧' ≫ e₂.inv
    have hy : y = 0 := by
      have h1 := h n hn1 (Ext.homEquiv.symm y)
      have h2 := congrArg Ext.homEquiv h1
      rw [Equiv.apply_symm_apply] at h2
      exact h2.trans (Ext.zero_hom _ _ _)
    have h3 : t⟦-i⟧' = 0 := by
      have h4 : t⟦-i⟧' = e₁.hom ≫ y ≫ e₂.hom := by simp [y]
      rw [h4, hy, zero_comp, comp_zero]
    exact (shiftFunctor (DerivedCategory C) (-i)).map_injective (by rw [h3, Functor.map_zero])
  · have h1 : (((singleFunctor C 0).obj A)⟦i⟧).IsLE (-i) := TStructure.t.isLE_shift _ 0 i (-i)
    have h2 : (((singleFunctor C 0).obj B)⟦j⟧).IsGE (-j) := TStructure.t.isGE_shift _ 0 j (-j)
    exact TStructure.t.zero t (-i) (-j) (by omega)

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) {V : X.left.Opens}

/-- **The structure sheaf on affine open subsets.** The structure sheaf of a scheme `X` is
quasi-coherent, and its sections over every affine open subset `U` form a finite `Γ(X, U)`-module
(`Coh`). -/
lemma coherent_unit (X : Scheme.{u}) : Coh (OO X) := by
  refine ⟨fun U hU => ⟨ModuleCat.of _ Γ(X, U), ⟨tildeSelf ≪≫
    (Scheme.Modules.restrictUnitIso hU.fromSpec).symm⟩⟩, fun U hU => ?_⟩
  exact Module.Finite.self Γ(X, U)

lemma test_zero (hV : IsAffineOpen V) {i j : ℤ} (hij : i ≠ j)
    (t : ((singleFunctor X.left.Modules 0).obj (Zf V))⟦i⟧ ⟶ EE (OO X.left) j) : t = 0 :=
  single_shift_eq_zero (AffineVanishing.acy_of_isAffineOpen _
    (coherent_unit X.left).1.isQuasicoherent hV) hij t

-- A function as a map out of the module representing sections.
def toMap (r : Γ(X.left, V)) : Zf V ⟶ OO X.left := (secEquiv V (OO X.left)).symm (toO r)

lemma secEquiv_toMap (r : Γ(X.left, V)) : secEquiv V (OO X.left) (toMap X r) = toO r :=
  Equiv.apply_symm_apply _ _

lemma test_span {B : Type u} (c : B → Γ(X.left, V))
    (hc : letI := secModule X V; ∃ bas : Module.Basis B k Γ(X.left, V), ⇑bas = c) (i : ℤ)
    (t : ((singleFunctor X.left.Modules 0).obj (Zf V))⟦i⟧ ⟶ EE (OO X.left) i) :
    letI := modulesLinear k X
    t ∈ Submodule.span k (Set.range fun b => testMap (OO X.left) (toMap X (c b)) i) := by
  let _ := modulesLinear k X
  let _ := secModule X V
  obtain ⟨bas, rfl⟩ := hc
  let Λ : Γ(X.left, V) →ₗ[k] (((singleFunctor X.left.Modules 0).obj (Zf V))⟦i⟧ ⟶
      EE (OO X.left) i) :=
    { toFun := fun r => testMap (OO X.left) (toMap X r) i
      map_add' := fun r r' => by
        have h1 : toMap X (r + r') = toMap X r + toMap X r' := by
          apply (secEquiv V _).injective
          rw [secEquiv_add, secEquiv_toMap, secEquiv_toMap, secEquiv_toMap]
          rfl
        rw [h1, testMap, Functor.map_add, Functor.map_add]
      map_smul' := fun a r => by
        have h1 : toMap X (a • r) = a • toMap X r := by
          apply (secEquiv V _).injective
          rw [secEquiv_eq (a • toMap X r)]
          refine Eq.trans ?_ (smul_app X a (toMap X r) V (one V)).symm
          rw [← secEquiv_eq, secEquiv_toMap, secEquiv_toMap]
          rfl
        rw [h1, testMap, Functor.map_smul, Functor.map_smul]
        rfl }
  obtain ⟨t', rfl⟩ := (shiftFunctor (DerivedCategory X.left.Modules) i).map_surjective t
  obtain ⟨φ, rfl⟩ := (singleFunctor X.left.Modules 0).map_surjective t'
  have h2 : ((singleFunctor X.left.Modules 0).map φ)⟦i⟧' = Λ (secEquiv V _ φ) := by
    have h5 : toMap X (secEquiv V _ φ) = φ := (secEquiv V _).symm_apply_apply φ
    change _ = testMap _ (toMap X (secEquiv V _ φ)) i
    rw [h5]
  rw [h2]
  have h3 : secEquiv V _ φ ∈ Submodule.span k (Set.range bas) := by
    rw [bas.span_eq]
    trivial
  have h4 := Submodule.mem_map_of_mem (f := Λ) h3
  rw [Submodule.map_span, ← Set.range_comp] at h4
  exact h4

end Test

end

end MathlibExt.AlgebraicGeometry.TwistComponents
