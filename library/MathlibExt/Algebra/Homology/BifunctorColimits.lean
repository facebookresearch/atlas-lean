/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Colimits and the total complex of a bifunctor

For a biadditive functor `F : 𝒜 ⥤ ℬ ⥤ 𝒟` of abelian categories and cochain complexes `A` and `B`,
this file studies the total complex of the bicomplex `F Aᵖ B^q` as a functor of each variable. It
preserves small colimits in `A` when `F` preserves them in the first variable (`preserves_T₁`), and
it is exact in `B` in each degree when every `F Aᵖ` is exact (`exact_T₂_lim`, `exact_T₂_colim`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExt.BifunctorColimits

universe w u₁ u₂ u₃

noncomputable section

variable {𝒜 : Type u₁} [Category.{w} 𝒜] [Abelian 𝒜]
  {ℬ : Type u₂} [Category.{w} ℬ] [Abelian ℬ]
  {𝒟 : Type u₃} [Category.{w} 𝒟] [Abelian 𝒟] [IsGrothendieckAbelian.{w} 𝒟]

instance hasColimitsOfShape_small (J : Type) : HasColimitsOfShape (Discrete J) 𝒟 := by
  have : HasColimitsOfShape (Discrete (ULift.{w} J)) 𝒟 := inferInstance
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift)

variable (F : 𝒜 ⥤ ℬ ⥤ 𝒟) [F.Additive] [∀ A, (F.obj A).Additive]

-- The total complex.
abbrev T (A : CochainComplex 𝒜 ℤ) (B : CochainComplex ℬ ℤ) : CochainComplex 𝒟 ℤ :=
  mapBifunctor A B F (ComplexShape.up ℤ)

-- The total complex on maps.
abbrev Tmap {A A' : CochainComplex 𝒜 ℤ} {B B' : CochainComplex ℬ ℤ} (f : A ⟶ A') (g : B ⟶ B') :
    T F A B ⟶ T F A' B' := mapBifunctorMap f g F (ComplexShape.up ℤ)

-- The total complex as a functor of the first variable.
abbrev T₁ (B : CochainComplex ℬ ℤ) : CochainComplex 𝒜 ℤ ⥤ CochainComplex 𝒟 ℤ :=
  F.map₂CochainComplex.flip.obj B

-- The total complex as a functor of the second variable.
abbrev T₂ (A : CochainComplex 𝒜 ℤ) : CochainComplex ℬ ℤ ⥤ CochainComplex 𝒟 ℤ :=
  F.map₂CochainComplex.obj A

-- The summands in a given total degree.
abbrev fib (n : ℤ) : Type :=
  ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}

-- The summands as a functor of the first variable.
@[simps]
def H₁ (B : CochainComplex ℬ ℤ) (n : ℤ) : CochainComplex 𝒜 ℤ ⥤ (Discrete (fib n) ⥤ 𝒟) where
  obj A := Discrete.functor fun i => (F.obj (A.X i.1.1)).obj (B.X i.1.2)
  map f := Discrete.natTrans fun i => (F.map (f.f i.as.1.1)).app (B.X i.as.1.2)

-- The summands as a functor of the second variable.
@[simps]
def H₂ (A : CochainComplex 𝒜 ℤ) (n : ℤ) : CochainComplex ℬ ℤ ⥤ (Discrete (fib n) ⥤ 𝒟) where
  obj B := Discrete.functor fun i => (F.obj (A.X i.1.1)).obj (B.X i.1.2)
  map f := Discrete.natTrans fun i => (F.obj (A.X i.as.1.1)).map (f.f i.as.1.2)

-- The degree `n` part of the total complex as a functor of the first variable.
def iso₁ (B : CochainComplex ℬ ℤ) (n : ℤ) :
    T₁ F B ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n ≅ H₁ F B n ⋙ colim :=
  NatIso.ofComponents (fun A => Iso.refl _) fun {A A'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    refine (ι_mapBifunctorMap f (𝟙 B) F (ComplexShape.up ℤ) i₁ i₂ n h).trans ?_
    refine Eq.trans ?_ (ι_colimMap ((H₁ F B n).map f) (Discrete.mk ⟨(i₁, i₂), h⟩)).symm
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

-- The degree `n` part of the total complex as a functor of the second variable.
def iso₂ (A : CochainComplex 𝒜 ℤ) (n : ℤ) :
    T₂ F A ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n ≅ H₂ F A n ⋙ colim :=
  NatIso.ofComponents (fun B => Iso.refl _) fun {B B'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    refine (ι_mapBifunctorMap (𝟙 A) f F (ComplexShape.up ℤ) i₁ i₂ n h).trans ?_
    refine Eq.trans ?_ (ι_colimMap ((H₂ F A n).map f) (Discrete.mk ⟨(i₁, i₂), h⟩)).symm
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

section Colimits

variable [HasColimitsOfSize.{w, w} 𝒜] [∀ B, PreservesColimitsOfSize.{w, w} (F.flip.obj B)]

instance preserves_H₁ (B : CochainComplex ℬ ℤ) (n : ℤ) :
    PreservesColimitsOfSize.{w, w} (H₁ F B n) := by
  refine ⟨fun {J} _ => ⟨fun {K} => ?_⟩⟩
  apply preservesColimit_of_evaluation
  intro i
  have h0 : PreservesColimitsOfShape J (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) i.as.1.1) :=
    inferInstance
  have h1 : PreservesColimitsOfShape J (F.flip.obj (B.X i.as.1.2)) := inferInstance
  have h2 : PreservesColimitsOfShape J (HomologicalComplex.eval 𝒜 (ComplexShape.up ℤ) i.as.1.1 ⋙
      F.flip.obj (B.X i.as.1.2)) := comp_preservesColimitsOfShape _ _
  exact h2.preservesColimit

/-- **Total complexes preserve colimits in the first variable.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive
functor of abelian categories, where `𝒜` has small colimits and `𝒟` is a Grothendieck abelian
category, such that `A ↦ F A B` preserves small colimits for every `B`. For every cochain complex
`B` of `ℬ`, the functor that sends a cochain complex `A` of `𝒜` to the total complex of the
bicomplex `F Aᵖ B^q` preserves small colimits. -/
instance preserves_T₁ (B : CochainComplex ℬ ℤ) : PreservesColimitsOfSize.{w, w} (T₁ F B) := by
  have h1 : ∀ n, PreservesColimitsOfSize.{w, w}
      (T₁ F B ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n) := fun n =>
    preservesColimits_of_natIso (iso₁ F B n).symm
  refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  exact HomologicalComplex.isColimitOfEval _ _ fun n => isColimitOfPreserves
    (T₁ F B ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n) hc

end Colimits

section Exact

instance colim_exact (J : Type) : PreservesFiniteLimits (colim : (Discrete J ⥤ 𝒟) ⥤ 𝒟) := by
  have h1 : HasExactColimitsOfShape (Discrete (ULift.{w} J)) 𝒟 := inferInstance
  have h2 : HasExactColimitsOfShape (Discrete J) 𝒟 :=
    HasExactColimitsOfShape.of_domain_equivalence 𝒟 (Discrete.equivalence Equiv.ulift)
  exact h2.preservesFiniteLimits

variable (A : CochainComplex 𝒜 ℤ) [∀ p, PreservesFiniteLimits (F.obj (A.X p))]
  [∀ p, PreservesFiniteColimits (F.obj (A.X p))]

instance exact_T₂_lim (n : ℤ) : PreservesFiniteLimits
    (T₂ F A ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n) := by
  have h1 : PreservesFiniteLimits (H₂ F A n) := by
    refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
    apply preservesLimit_of_evaluation
    intro i
    have h1 : PreservesFiniteLimits (HomologicalComplex.eval ℬ (ComplexShape.up ℤ) i.as.1.2 ⋙
      F.obj (A.X i.as.1.1)) := comp_preservesFiniteLimits _ _
    exact (h1.preservesFiniteLimits J).preservesLimit
  have h2 : PreservesFiniteLimits (H₂ F A n ⋙ colim) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (iso₂ F A n).symm

instance exact_T₂_colim (n : ℤ) : PreservesFiniteColimits
    (T₂ F A ⋙ HomologicalComplex.eval 𝒟 (ComplexShape.up ℤ) n) := by
  have h1 : PreservesFiniteColimits (H₂ F A n) := by
    refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
    apply preservesColimit_of_evaluation
    intro i
    have h1 : PreservesFiniteColimits (HomologicalComplex.eval ℬ (ComplexShape.up ℤ) i.as.1.2 ⋙
      F.obj (A.X i.as.1.1)) := comp_preservesFiniteColimits _ _
    exact (h1.preservesFiniteColimits J).preservesColimit
  have h2 : PreservesFiniteColimits (H₂ F A n ⋙ colim) := comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_natIso (iso₂ F A n).symm

end Exact

section Single

variable (Z : 𝒜) (B : CochainComplex ℬ ℤ)

-- The comparison with a complex concentrated in degree zero.
def γ : ((F.obj Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj B ⟶
    T F ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj Z) B where
  f n := (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv).app (B.X n) ≫
    ιMapBifunctor _ B F (ComplexShape.up ℤ) 0 n n (zero_add n)
  comm' n m h := by
    have h1 : (ComplexShape.up ℤ).Rel 0 1 := by simp
    have h2 : ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj Z).d 0 1 = 0 :=
      HomologicalComplex.single_obj_d _ _ _ _ _
    have h3 : n + 1 = m := h
    rw [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
      mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ F (ComplexShape.up ℤ) h1 n m (by
        change 1 + n = m
        omega), h2, Functor.map_zero, NatTrans.app_zero, zero_comp, smul_zero, zero_add,
      mapBifunctor.d₂_eq _ _ F (ComplexShape.up ℤ) 0 h m (zero_add m)]
    have h4 : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        ((0 : ℤ), n) = 1 := by simp
    rw [h4, one_smul]
    change _ = (F.obj Z).map (B.d n m) ≫ _
    rw [← Category.assoc, ← Category.assoc, ← NatTrans.naturality]

-- The inverse comparison.
def γinv (n : ℤ) : (T F ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj Z) B).X n ⟶
    (F.obj Z).obj (B.X n) :=
  mapBifunctorDesc fun i₁ i₂ h =>
    if h0 : i₁ = 0 then
      (F.map (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Z i₁ h0).hom).app
        (B.X i₂) ≫ (F.obj Z).map (B.XIsoOfEq (show i₂ = n by
          have h1 : i₁ + i₂ = n := h
          omega)).hom
    else 0

lemma isIso_γ (n : ℤ) : IsIso ((γ F Z B).f n) := by
  have h1 : (γ F Z B).f n ≫ γinv F Z B n = 𝟙 _ := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, γinv, ι_mapBifunctorDesc, dite_eq_left rfl]
    have h2 : (B.XIsoOfEq (rfl : n = n)).hom = 𝟙 _ := B.XIsoOfEq_rfl n ▸ rfl
    rw [h2, CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app, ← F.map_comp]
    have h3 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv ≫
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Z 0 rfl).hom = 𝟙 Z :=
      Iso.inv_hom_id _
    rw [h3, F.map_id, NatTrans.id_app]
    rfl
  have h2 : Epi ((γ F Z B).f n) := by
    refine ⟨fun {W} f g hfg => ?_⟩
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    have h3 : i₁ + i₂ = n := h
    by_cases h0 : i₁ = 0
    · subst h0
      obtain rfl : i₂ = n := by omega
      have h4 : (F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom).app
          (B.X i₂) ≫ (γ F Z B).f i₂ = ιMapBifunctor _ B F (ComplexShape.up ℤ) 0 i₂ i₂ h := by
        change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, ← NatTrans.comp_app, ← F.map_comp, Iso.hom_inv_id, F.map_id,
          NatTrans.id_app, Category.id_comp]
      rw [← h4, Category.assoc, Category.assoc, hfg]
    · have h4 : IsZero ((F.obj (((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj Z).X
          i₁)).obj (B.X i₂)) :=
        ((evaluation ℬ 𝒟).obj (B.X i₂)).map_isZero (F.map_isZero
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ h0))
      exact h4.eq_of_src _ _
  have h5 : IsSplitMono ((γ F Z B).f n) := IsSplitMono.mk' ⟨_, h1⟩
  exact isIso_of_mono_of_epi _

end Single

end

end MathlibExt.BifunctorColimits
