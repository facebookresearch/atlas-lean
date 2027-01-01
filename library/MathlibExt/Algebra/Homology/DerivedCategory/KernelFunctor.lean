/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The kernel of an epimorphism of exact functors, in the derived category

The kernel of an epimorphism `r : P ⟶ D` between exact functors is an exact functor (`kerF`), and
the functors that `ker r`, `P` and `D` induce on derived categories are related by a natural
distinguished triangle (`dist`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace MathlibExt.KernelFunctor

universe v u v' u' wC wD

noncomputable section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ]
  {P D : 𝒜 ⥤ ℬ} (r : P ⟶ D)

/-- **Kernel of a natural transformation.** For a natural transformation `r : P ⟶ D` between
functors with values in an abelian category, the functor that sends `M` to the kernel of
`r.app M`. -/
@[simps]
def kerF : 𝒜 ⥤ ℬ where
  obj M := kernel (r.app M)
  map f := kernel.map _ _ (P.map f) (D.map f) (r.naturality f).symm

-- The inclusion of the kernel.
@[simps]
def kerι : kerF r ⟶ P where
  app M := kernel.ι (r.app M)
  naturality _ _ _ := kernel.lift_ι _ _ _

omit [Abelian 𝒜] in
lemma kerι_r (M : 𝒜) : (kerι r).app M ≫ r.app M = 0 := kernel.condition _

instance instMonoKerιApp (M : 𝒜) : Mono ((kerι r).app M) := inferInstanceAs (Mono (kernel.ι _))

-- Lift a morphism to the kernel.
def kerLift {A : ℬ} {M : 𝒜} (x : A ⟶ P.obj M) (h : x ≫ r.app M = 0) : A ⟶ (kerF r).obj M :=
  kernel.lift _ x h

omit [Abelian 𝒜] in
@[reassoc (attr := simp)]
lemma kerLift_ι {A : ℬ} {M : 𝒜} (x : A ⟶ P.obj M) (h : x ≫ r.app M = 0) :
    kerLift r x h ≫ (kerι r).app M = x := kernel.lift_ι _ _ _

variable [P.Additive] [D.Additive]

instance instAdditiveKerF : (kerF r).Additive where
  map_add {M N f g} := by
    rw [← cancel_mono ((kerι r).app N), Preadditive.add_comp, (kerι r).naturality,
      (kerι r).naturality, (kerι r).naturality, P.map_add, Preadditive.comp_add]

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits D]
  [PreservesFiniteColimits D] [hr : ∀ M, Epi (r.app M)]

omit [PreservesFiniteColimits P] [PreservesFiniteColimits D] hr in
lemma kerF_mono_exact (S : ShortComplex 𝒜) (hS : S.ShortExact) :
    (S.map (kerF r)).Exact ∧ Mono ((kerF r).map S.f) := by
  have hP := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono P).1 inferInstance S hS
  have hD := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono D).1 inferInstance S hS
  have := hP.2
  have := hD.2
  constructor
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x₂ hx₂
    change A ⟶ (kerF r).obj S.X₂ at x₂
    change x₂ ≫ (kerF r).map S.g = 0 at hx₂
    have h1 : (x₂ ≫ (kerι r).app S.X₂) ≫ P.map S.g = 0 := by
      rw [Category.assoc, ← (kerι r).naturality, ← Category.assoc, hx₂, zero_comp]
    have : Mono (S.map P).f := hP.2
    let x₁ : A ⟶ P.obj S.X₁ := hP.1.lift (x₂ ≫ (kerι r).app S.X₂) h1
    have hx₁ : x₁ ≫ P.map S.f = x₂ ≫ (kerι r).app S.X₂ := hP.1.lift_f _ _
    have h2 : x₁ ≫ r.app S.X₁ = 0 := by
      rw [← cancel_mono (D.map S.f), Category.assoc, ← r.naturality, ← Category.assoc, hx₁,
        Category.assoc, kerι_r, comp_zero, zero_comp]
    refine ⟨A, 𝟙 A, inferInstance, kerLift r x₁ h2, ?_⟩
    rw [Category.id_comp, ← cancel_mono ((kerι r).app S.X₂)]
    change _ = (kerLift r x₁ h2 ≫ (kerF r).map S.f) ≫ _
    rw [Category.assoc, (kerι r).naturality, kerLift_ι_assoc, hx₁]
  · have : Mono ((kerF r).map S.f ≫ (kerι r).app S.X₂) := by
      rw [(kerι r).naturality]
      infer_instance
    exact mono_of_mono _ ((kerι r).app S.X₂)

omit [PreservesFiniteLimits P] [PreservesFiniteColimits D] in
lemma kerF_epi (S : ShortComplex 𝒜) (hS : S.ShortExact) : Epi ((kerF r).map S.g) := by
  have hD := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono D).1 inferInstance S hS
  have hP := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi P).1 inferInstance S hS
  have := hP.2
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A', π, hπ, x₂, hx₂⟩ := surjective_up_to_refinements_of_epi (P.map S.g)
    (y ≫ (kerι r).app S.X₃)
  have h1 : (x₂ ≫ r.app S.X₂) ≫ D.map S.g = 0 := by
    rw [Category.assoc, ← r.naturality, ← Category.assoc, ← hx₂, Category.assoc, Category.assoc,
      kerι_r, comp_zero, comp_zero]
  have : Mono (S.map D).f := hD.2
  let w : A' ⟶ D.obj S.X₁ := hD.1.lift (x₂ ≫ r.app S.X₂) h1
  have hw : w ≫ D.map S.f = x₂ ≫ r.app S.X₂ := hD.1.lift_f _ _
  obtain ⟨A'', π', hπ', x₁, hx₁⟩ := surjective_up_to_refinements_of_epi (r.app S.X₁) w
  have h2 : (π' ≫ x₂ - x₁ ≫ P.map S.f) ≫ r.app S.X₂ = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, r.naturality, ← hw,
      ← Category.assoc, ← Category.assoc, hx₁, sub_self]
  refine ⟨A'', π' ≫ π, inferInstance, kerLift r _ h2, ?_⟩
  rw [← cancel_mono ((kerι r).app S.X₃), Category.assoc, Category.assoc, Category.assoc,
    (kerι r).naturality, kerLift_ι_assoc, Preadditive.sub_comp, Category.assoc, Category.assoc,
    ← P.map_comp, S.zero, P.map_zero, comp_zero, sub_zero, hx₂]

instance instPreservesFiniteLimitsKerF : PreservesFiniteLimits (kerF r) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 (kerF_mono_exact r)

instance instPreservesFiniteColimitsKerF : PreservesFiniteColimits (kerF r) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2
    fun S hS => ⟨(kerF_mono_exact r S hS).1, kerF_epi r S hS⟩

-- The short exact sequence of complexes.
def kerSC (K : CochainComplex 𝒜 ℤ) : ShortComplex (CochainComplex ℬ ℤ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex (kerι r) (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex r (ComplexShape.up ℤ)).app K) (by
      ext i
      exact kerι_r r (K.X i))

omit [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits D]
  [PreservesFiniteColimits D] in
lemma kerSC_shortExact (K : CochainComplex 𝒜 ℤ) : (kerSC r K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (r.app (K.X i)))
          mono_f := inferInstanceAs (Mono ((kerι r).app (K.X i)))
          epi_g := hr (K.X i) }

-- The map of short exact sequences.
def kerSC_map {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) : kerSC r K ⟶ kerSC r L where
  τ₁ := ((kerF r).mapHomologicalComplex _).map f
  τ₂ := (P.mapHomologicalComplex _).map f
  τ₃ := (D.mapHomologicalComplex _).map f
  comm₁₂ := (NatTrans.mapHomologicalComplex (kerι r) (ComplexShape.up ℤ)).naturality f
  comm₂₃ := (NatTrans.mapHomologicalComplex r (ComplexShape.up ℤ)).naturality f

variable [HasDerivedCategory.{wC} 𝒜] [HasDerivedCategory.{wD} ℬ]

omit [Abelian ℬ] [HasDerivedCategory.{wD} ℬ] in
lemma aux_iso {A A' B B' : ℬ} (a : A ⟶ A') (i : A' ⟶ B') (b : B ≅ B') :
    (a ≫ i ≫ b.inv) ≫ b.hom = a ≫ i := by simp

omit [Abelian ℬ] [HasDerivedCategory.{wD} ℬ] in
lemma aux_paste {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : ℬ} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {f₄ : A₄ ⟶ B₄} {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃}
    {b₃ : B₃ ⟶ B₄} (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃) (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) :
    f₁ ≫ b₁ ≫ b₂ ≫ b₃ = (a₁ ≫ a₂ ≫ a₃) ≫ f₄ := by
  rw [Category.assoc, Category.assoc, ← h₃, ← Category.assoc a₂, ← h₂, ← Category.assoc, h₁]
  simp only [Category.assoc]

-- The connecting map on complexes.
def δC : DerivedCategory.Q ⋙ D.mapDerivedCategory ⟶
    DerivedCategory.Q ⋙ (kerF r).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory ℬ) (1 : ℤ) where
  app K := D.mapDerivedCategoryFactors.hom.app K ≫ triangleOfSESδ (kerSC_shortExact r K) ≫
    ((kerF r).mapDerivedCategoryFactors.inv.app K)⟦(1 : ℤ)⟧'
  naturality {K L} f := by
    have h1 := triangleOfSESδ_naturality (kerSC_shortExact r K) (kerSC_shortExact r L)
      (kerSC_map r f)
    have h3 := congrArg (fun a => a⟦(1 : ℤ)⟧') ((kerF r).mapDerivedCategoryFactors.inv.naturality f)
    simp only [Functor.map_comp] at h3
    exact aux_paste (D.mapDerivedCategoryFactors.hom.naturality f) h1.symm h3

/-- **Connecting map of a natural epimorphism.** Let `r : P ⟶ D` be a natural transformation between
additive exact functors of abelian categories all of whose components are epimorphisms. The natural
transformation, on derived categories, from the functor induced by `D` to the functor induced by the
kernel of `r` (`kerF`) followed by the shift by `1`, given by the connecting maps of the short exact
sequences of complexes `0 → ker r → P → D → 0`. -/
def δD : D.mapDerivedCategory ⟶
    (kerF r).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory ℬ) (1 : ℤ) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ D.mapDerivedCategory) D.mapDerivedCategory := ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ (kerF r).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory ℬ) (1 : ℤ))
      ((kerF r).mapDerivedCategory ⋙ shiftFunctor (DerivedCategory ℬ) (1 : ℤ)) := ⟨Iso.refl _⟩
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ D.mapDerivedCategory) (DerivedCategory.Q ⋙ (kerF r).mapDerivedCategory ⋙
      shiftFunctor (DerivedCategory ℬ) (1 : ℤ)) _ _ (δC r)

lemma δD_app (K : CochainComplex 𝒜 ℤ) : (δD r).app (DerivedCategory.Q.obj K) = (δC r).app K := by
  dsimp only [δD]
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ _).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Distinguished triangle of a natural epimorphism.** Let `r : P ⟶ D` be a natural transformation
between additive exact functors of abelian categories all of whose components are epimorphisms. For
every object `M` of the derived category, the maps that the inclusion of the kernel of `r` and `r`
induce on derived categories and the connecting map `δD r` form a distinguished triangle
`(ker r) M ⟶ P M ⟶ D M ⟶ ((ker r) M)⟦1⟧`. -/
lemma dist (M : DerivedCategory 𝒜) :
    Triangle.mk ((NatTrans.mapDerivedCategory (kerι r)).app M)
      ((NatTrans.mapDerivedCategory r).app M) ((δD r).app M) ∈ distTriang (DerivedCategory ℬ) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ M) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso M⟩⟩
  have h1 : Triangle.mk ((NatTrans.mapDerivedCategory (kerι r)).app (DerivedCategory.Q.obj K))
      ((NatTrans.mapDerivedCategory r).app (DerivedCategory.Q.obj K))
      ((δD r).app (DerivedCategory.Q.obj K)) ∈ distTriang (DerivedCategory ℬ) := by
    refine isomorphic_distinguished _ (triangleOfSES_distinguished (kerSC_shortExact r K)) _ ?_
    refine Triangle.isoMk _ _ ((kerF r).mapDerivedCategoryFactors.app K)
      (P.mapDerivedCategoryFactors.app K) (D.mapDerivedCategoryFactors.app K) ?_ ?_ ?_
    · refine (congrArg (· ≫ P.mapDerivedCategoryFactors.hom.app K)
        (NatTrans.mapDerivedCategory_app_Q_obj (kerι r) K)).trans ?_
      exact aux_iso _ _ (P.mapDerivedCategoryFactors.app K)
    · refine (congrArg (· ≫ D.mapDerivedCategoryFactors.hom.app K)
        (NatTrans.mapDerivedCategory_app_Q_obj r K)).trans ?_
      exact aux_iso _ _ (D.mapDerivedCategoryFactors.app K)
    · refine (congrArg (· ≫ ((kerF r).mapDerivedCategoryFactors.hom.app K)⟦(1 : ℤ)⟧')
        (δD_app r K)).trans ?_
      exact aux_iso (D.mapDerivedCategoryFactors.hom.app K) (triangleOfSESδ (kerSC_shortExact r K))
        ((shiftFunctor _ (1 : ℤ)).mapIso ((kerF r).mapDerivedCategoryFactors.app K))
  refine isomorphic_distinguished _ h1 _ (Triangle.isoMk _ _
    ((kerF r).mapDerivedCategory.mapIso e.symm) (P.mapDerivedCategory.mapIso e.symm)
    (D.mapDerivedCategory.mapIso e.symm) ?_ ?_ ?_)
  · exact ((NatTrans.mapDerivedCategory (kerι r)).naturality e.inv).symm
  · exact ((NatTrans.mapDerivedCategory r).naturality e.inv).symm
  · exact ((δD r).naturality e.inv).symm

end

end MathlibExt.KernelFunctor
