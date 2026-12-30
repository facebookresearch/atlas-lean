/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BifunctorColimits
public import MathlibExt.Algebra.Homology.BifunctorComparison

/-!
# Total complexes with a complex concentrated in one degree

The total complex of a biadditive functor `F` at a cochain complex and at an object placed in one
degree is, up to a shift, the termwise functor `F _ Z` (`shNat`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExt.BifunctorSingleRight

open BifunctorColimits

universe w u₁ u₂ u₃

noncomputable section

variable {𝒜 : Type u₁} [Category.{w} 𝒜] [Abelian 𝒜]
  {ℬ : Type u₂} [Category.{w} ℬ] [Abelian ℬ]
  {𝒟 : Type u₃} [Category.{w} 𝒟] [Abelian 𝒟] [IsGrothendieckAbelian.{w} 𝒟]
  (F : 𝒜 ⥤ ℬ ⥤ 𝒟) [F.Additive] [∀ A, (F.obj A).Additive] (Z : ℬ)

instance instAdditiveFlipObj : (F.flip.obj Z).Additive := ⟨fun {M N f g} => by
  change (F.map (f + g)).app Z = _
  rw [F.map_add]
  rfl⟩

-- The single complex.
abbrev sg : CochainComplex ℬ ℤ := (HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj Z

-- The comparison with a complex concentrated in degree zero.
def γ (A : CochainComplex 𝒜 ℤ) :
    ((F.flip.obj Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ T F A (sg Z) where
  f n := (F.obj (A.X n)).map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv ≫
    ιMapBifunctor A (sg Z) F (ComplexShape.up ℤ) n 0 n (add_zero n)
  comm' n m h := by
    have h3 : n + 1 = m := h
    subst h3
    have h2 : (sg Z).d 0 (0 + 1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
    rw [Category.assoc, BifunctorComparison.ι_d A (sg Z) F n 0 n (n + 1) (add_zero n) (by omega)
      (by omega), h2, Functor.map_zero, zero_comp, smul_zero, add_zero]
    change _ = (F.map (A.d n (n + 1))).app Z ≫ _
    rw [← Category.assoc, ← Category.assoc, (F.map (A.d n (n + 1))).naturality]

lemma γ_naturality {A A' : CochainComplex 𝒜 ℤ} (f : A ⟶ A') :
    γ F Z A ≫ Tmap F f (𝟙 (sg Z)) =
      ((F.flip.obj Z).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ γ F Z A' := by
  apply HomologicalComplex.hom_ext
  intro n
  change (_ ≫ _) ≫ _ = (F.map (f.f n)).app Z ≫ _ ≫ _
  rw [Category.assoc, ι_mapBifunctorMap, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc, ← Category.assoc, (F.map (f.f n)).naturality]

-- The inverse comparison.
def γinv (A : CochainComplex 𝒜 ℤ) (n : ℤ) : (T F A (sg Z)).X n ⟶ (F.obj (A.X n)).obj Z :=
  mapBifunctorDesc fun i₁ i₂ h =>
    if h0 : i₂ = 0 then
      (F.obj (A.X i₁)).map
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Z i₂ h0).hom ≫
        (F.map (A.XIsoOfEq (show i₁ = n by
          have h1 : i₁ + i₂ = n := h
          omega)).hom).app Z
    else 0

lemma isIso_γ (A : CochainComplex 𝒜 ℤ) (n : ℤ) : IsIso ((γ F Z A).f n) := by
  have h1 : (γ F Z A).f n ≫ γinv F Z A n = 𝟙 _ := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, γinv, ι_mapBifunctorDesc, dite_eq_left rfl]
    have h2 : (A.XIsoOfEq (rfl : n = n)).hom = 𝟙 _ := A.XIsoOfEq_rfl n ▸ rfl
    rw [h2, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, ← Functor.map_comp]
    have h3 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv ≫
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 Z 0 rfl).hom = 𝟙 Z :=
      Iso.inv_hom_id _
    rw [h3, CategoryTheory.Functor.map_id]
    rfl
  have h2 : Epi ((γ F Z A).f n) := by
    refine ⟨fun {W} f g hfg => ?_⟩
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    have h3 : i₁ + i₂ = n := h
    by_cases h0 : i₂ = 0
    · subst h0
      obtain rfl : i₁ = n := by omega
      have h4 : (F.obj (A.X i₁)).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom ≫
          (γ F Z A).f i₁ = ιMapBifunctor A (sg Z) F (ComplexShape.up ℤ) i₁ 0 i₁ h := by
        change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      rw [← h4, Category.assoc, Category.assoc, hfg]
    · have h4 : IsZero ((F.obj (A.X i₁)).obj ((sg Z).X i₂)) :=
        (F.obj (A.X i₁)).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h0)
      exact h4.eq_of_src _ _
  have h5 : IsSplitMono ((γ F Z A).f n) := IsSplitMono.mk' ⟨_, h1⟩
  exact isIso_of_mono_of_epi _

instance instIsIsoγ (A : CochainComplex 𝒜 ℤ) : IsIso (γ F Z A) :=
  haveI : ∀ n, IsIso ((γ F Z A).f n) := isIso_γ F Z A
  HomologicalComplex.Hom.isIso_of_components _

-- Naturality of the shift isomorphism in the first variable.
lemma shift₂_naturality {A A' : CochainComplex 𝒜 ℤ} (f : A ⟶ A') (B : CochainComplex ℬ ℤ) (y : ℤ) :
    Tmap F f (𝟙 (B⟦y⟧)) ≫ (CochainComplex.mapBifunctorShift₂Iso A' B F y).hom =
      (CochainComplex.mapBifunctorShift₂Iso A B F y).hom ≫ (Tmap F f (𝟙 B))⟦y⟧' := by
  ext n p q h
  simp [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ _ (q + y) (n + y) rfl rfl,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ _ (q + y) (n + y) rfl rfl]

/-- **Total complex with a shifted single complex.** Let `F : 𝒜 ⥤ ℬ ⥤ 𝒟` be a biadditive functor of
abelian categories, where `𝒟` is a Grothendieck abelian category, let `Z` be an object of `ℬ` and
`y` an integer. The total complex of `F` at a cochain complex `A` of `𝒜` and the shift by `y` of
`Z`, placed in degree `0`, is isomorphic to the shift by `y` of the complex with terms `F Aⁿ Z`,
naturally in `A`. -/
def shNat (y : ℤ) : T₁ F ((sg Z)⟦y⟧) ≅ (F.flip.obj Z).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    CategoryTheory.shiftFunctor (CochainComplex 𝒟 ℤ) y :=
  NatIso.ofComponents (fun A => CochainComplex.mapBifunctorShift₂Iso A (sg Z) F y ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex 𝒟 ℤ) y).mapIso (asIso (γ F Z A)).symm)
    fun {A A'} g => by
      have h1 := shift₂_naturality F g (sg Z) y
      have h2 : Tmap F g (𝟙 (sg Z)) ≫ inv (γ F Z A') = inv (γ F Z A) ≫
          ((F.flip.obj Z).mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact γ_naturality F Z g
      change Tmap F g (𝟙 ((sg Z)⟦y⟧)) ≫ (CochainComplex.mapBifunctorShift₂Iso A' (sg Z) F y).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex 𝒟 ℤ) y).map (inv (γ F Z A')) =
        ((CochainComplex.mapBifunctorShift₂Iso A (sg Z) F y).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex 𝒟 ℤ) y).map (inv (γ F Z A))) ≫
        (CategoryTheory.shiftFunctor (CochainComplex 𝒟 ℤ) y).map
          (((F.flip.obj Z).mapHomologicalComplex (ComplexShape.up ℤ)).map g)
      rw [reassoc_of% h1, ← Functor.map_comp, h2, Functor.map_comp, Category.assoc]

end

end MathlibExt.BifunctorSingleRight
