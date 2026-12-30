/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KernelFunctor
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The evaluation triangle of a twist

For exact functors `P₁` and `P₂` with maps to a common functor `D₀`, the first one an epimorphism,
and a right adjoint `F` of `P₂` with right derived functor `RF`, the twist functor
`M ↦ RF (ker (P₁ ⟶ D₀) M)⟦1⟧` (`TT₀`) and its evaluation triangle (`dist_twist`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace MathlibExt.TwistTriangle

open KernelFunctor DerivedAdjunction

universe w v u v' u' wC wD

noncomputable section

lemma linear_of_adj {k : Type*} [Ring k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.Linear k] {M N : D} (c : k) (f : M ⟶ N) :
    R.map (c • f) = c • R.map f := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, adj.counit_naturality,
    L.map_smul, Linear.smul_comp, adj.counit_naturality, Linear.comp_smul]

lemma aux_inv {C : Type*} [Category* C] {A B A' B' : C} (a : A ⟶ B) [IsIso a] (a' : A' ⟶ B')
    [IsIso a'] (f : A ⟶ A') (g : B ⟶ B') (h : f ≫ a' = a ≫ g) : g ≫ inv a' = inv a ≫ f := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

lemma exists_shift {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    ∃ h', Triangle.mk (f⟦(1 : ℤ)⟧') (g⟦(1 : ℤ)⟧') h' ∈ distTriang C := by
  have h1 := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
  refine ⟨-h⟦(1 : ℤ)⟧', isomorphic_distinguished _ h1 _ (Triangle.isoMk _ _ (Iso.refl _)
    ⟨-𝟙 (Y⟦(1 : ℤ)⟧), -𝟙 (Y⟦(1 : ℤ)⟧), by simp [Triangle.rotate], by simp [Triangle.rotate]⟩
    (Iso.refl _) ?_ ?_ ?_)⟩
  · simp [Triangle.rotate]
  · simp [Triangle.rotate]
  · simp [Triangle.rotate]

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{wC} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [IsGrothendieckAbelian.{w} ℬ]
  [HasDerivedCategory.{wD} ℬ]
  {P₁ P₂ D₀ : 𝒜 ⥤ ℬ} [P₁.Additive] [P₂.Additive] [D₀.Additive]
  [PreservesFiniteLimits P₁] [PreservesFiniteColimits P₁]
  [PreservesFiniteLimits P₂] [PreservesFiniteColimits P₂]
  [PreservesFiniteLimits D₀] [PreservesFiniteColimits D₀]
  {F : ℬ ⥤ 𝒜} [F.Additive] (adj : P₂ ⊣ F)
  (r₁ : P₁ ⟶ D₀) [hr : ∀ M, Epi (r₁.app M)] (r₂ : P₂ ⟶ D₀)
  {RF : DerivedCategory ℬ ⥤ DerivedCategory 𝒜}
  (β : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [hβ : RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ))]

/-- **Unit of a derived adjunction along a quotient.** Let `P₂ : 𝒜 ⥤ ℬ` be an additive exact functor
of abelian categories, where `ℬ` is a Grothendieck abelian category, `F` an additive right adjoint
of `P₂`, `RF` a right derived functor of `F`, and `r₂ : P₂ ⟶ D₀` a natural transformation to an
additive exact functor. The natural map `M ⟶ RF (D₀ M)` on the derived category of `𝒜`, the unit of
the derived adjunction (`DerivedAdjunction.adjD`) followed by the image of `r₂`. -/
def ζ : 𝟭 (DerivedCategory 𝒜) ⟶ D₀.mapDerivedCategory ⋙ RF :=
  (adjD adj β).unit ≫ Functor.whiskerRight (NatTrans.mapDerivedCategory r₂) RF

lemma ζ_app (N : DerivedCategory 𝒜) : (ζ adj r₂ β).app N =
    (adjD adj β).homEquiv _ _ ((NatTrans.mapDerivedCategory r₂).app N) := by
  rw [Adjunction.homEquiv_unit]
  rfl

-- The canonical map is an isomorphism where the derived direct image is computed termwise.
lemma isIso_ζ_Q (K : CochainComplex 𝒜 ℤ) (h₁ : ∀ M, IsIso (adj.homEquiv _ _ (r₂.app M)))
    (h₂ : IsIso (β.app ((D₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :
    IsIso ((ζ adj r₂ β).app (DerivedCategory.Q.obj K)) := by
  rw [ζ_app, NatTrans.mapDerivedCategory_app_Q_obj, ← Category.assoc,
    Adjunction.homEquiv_naturality_right, adjD_homEquiv]
  let f := (adjC adj).homEquiv K _
    ((NatTrans.mapHomologicalComplex r₂ (ComplexShape.up ℤ)).app K)
  have h3 : ∀ i, IsIso (f.f i) := fun i => by
    have h4 : f.f i = adj.homEquiv _ _ (r₂.app (K.X i)) := by
      rw [Adjunction.homEquiv_unit]
      change ((adjC adj).homEquiv K _ _).f i = _
      rw [Adjunction.homEquiv_unit]
      rfl
    rw [h4]
    exact h₁ _
  have h5 : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  have h6 : IsIso (DerivedCategory.Q.map f) := inferInstance
  have h7 : IsIso (DerivedCategory.Q.map f ≫
    β.app ((D₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := inferInstance
  exact inferInstance

variable (J : ObjectProperty (DerivedCategory 𝒜)) (hζ : ∀ N, J N → IsIso ((ζ adj r₂ β).app N))

-- The functor `P`.
abbrev PP : J.FullSubcategory ⥤ DerivedCategory 𝒜 := J.ι ⋙ P₁.mapDerivedCategory ⋙ RF

/-- **Twist functor of a natural transformation.** For a natural epimorphism `r₁ : P₁ ⟶ D₀` between
additive exact functors `𝒜 ⥤ ℬ` of abelian categories and a functor `RF` from the derived category
of `ℬ` to that of `𝒜`, the functor `M ↦ RF ((ker r₁) M)⟦1⟧` from the derived category of `𝒜` to
itself. -/
abbrev TT₀ : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜 :=
  (kerF r₁).mapDerivedCategory ⋙ RF ⋙ shiftFunctor (DerivedCategory 𝒜) (1 : ℤ)

-- The twist functor.
abbrev TT : J.FullSubcategory ⥤ DerivedCategory 𝒜 := J.ι ⋙ TT₀ r₁ (RF := RF)

-- The evaluation map.
def cc : PP (P₁ := P₁) (RF := RF) J ⟶ J.ι where
  app M := RF.map ((NatTrans.mapDerivedCategory r₁).app M.obj) ≫
    @inv _ _ _ _ ((ζ adj r₂ β).app M.obj) (hζ _ M.property)
  naturality {M N} f := by
    have := hζ _ M.property
    have := hζ _ N.property
    have h1 := aux_inv ((ζ adj r₂ β).app M.obj) ((ζ adj r₂ β).app N.obj) f.hom
      (RF.map (D₀.mapDerivedCategory.map f.hom)) ((ζ adj r₂ β).naturality f.hom)
    have h2 := congrArg RF.map ((NatTrans.mapDerivedCategory r₁).naturality f.hom)
    rw [Functor.map_comp, Functor.map_comp] at h2
    change RF.map (P₁.mapDerivedCategory.map f.hom) ≫ _ ≫ _ = (_ ≫ _) ≫ f.hom
    rw [← Category.assoc, h2, Category.assoc, Category.assoc, h1]

variable [RF.CommShift ℤ]

-- The map to the twist.
def ηη : J.ι ⟶ TT r₁ (RF := RF) J where
  app M := (ζ adj r₂ β).app M.obj ≫ RF.map ((δD r₁).app M.obj) ≫
    (RF.commShiftIso (1 : ℤ)).hom.app _
  naturality {M N} f := by
    have h2 := congrArg RF.map ((δD r₁).naturality f.hom)
    rw [Functor.map_comp, Functor.map_comp] at h2
    exact aux_paste ((ζ adj r₂ β).naturality f.hom) h2
      ((RF.commShiftIso (1 : ℤ)).hom.naturality ((kerF r₁).mapDerivedCategory.map f.hom))

-- The connecting map.
def δδ : TT r₁ (RF := RF) J ⟶
    PP (P₁ := P₁) (RF := RF) J ⋙ shiftFunctor (DerivedCategory 𝒜) (1 : ℤ) where
  app M := -(RF.map ((NatTrans.mapDerivedCategory (kerι r₁)).app M.obj))⟦(1 : ℤ)⟧'
  naturality {M N} f := by
    have h2 := congrArg (fun a => (RF.map a)⟦(1 : ℤ)⟧')
      ((NatTrans.mapDerivedCategory (kerι r₁)).naturality f.hom)
    simp only [Functor.map_comp] at h2
    change (RF.map ((kerF r₁).mapDerivedCategory.map f.hom))⟦(1 : ℤ)⟧' ≫ (-_) =
      (-_) ≫ (RF.map (P₁.mapDerivedCategory.map f.hom))⟦(1 : ℤ)⟧'
    rw [Preadditive.comp_neg, Preadditive.neg_comp, h2]

/-- **Evaluation triangle.** Let `P₁`, `P₂` and `D₀` be additive exact functors `𝒜 ⥤ ℬ` of abelian
categories, where `ℬ` is a Grothendieck abelian category, `r₁ : P₁ ⟶ D₀` a natural epimorphism,
`r₂ : P₂ ⟶ D₀` a natural transformation and `F` an additive right adjoint of `P₂` with a
triangulated right derived functor `RF`. Let `J` be a class of objects of the derived category of
`𝒜` at which the map `ζ : M ⟶ RF (D₀ M)` is an isomorphism. For every `M` in `J`, the maps `cc`,
`ηη` and `δδ` form a distinguished triangle `RF (P₁ M) ⟶ M ⟶ T M ⟶ (RF (P₁ M))⟦1⟧`, where `T` is the
twist functor `TT₀ r₁`. -/
lemma dist_twist [RF.IsTriangulated] (M : J.FullSubcategory) :
    Triangle.mk ((cc adj r₁ r₂ β J hζ).app M) ((ηη adj r₁ r₂ β J).app M)
      ((δδ r₁ (RF := RF) J).app M) ∈ distTriang (DerivedCategory 𝒜) := by
  have h1 := hζ _ M.property
  have h2 := RF.map_distinguished _ (rot_of_distTriang _ (dist r₁ M.obj))
  refine isomorphic_distinguished _ h2 _ (Iso.symm (Triangle.isoMk _ _ (Iso.refl _)
    (asIso ((ζ adj r₂ β).app M.obj)).symm ((RF.commShiftIso (1 : ℤ)).app _) ?_ ?_ ?_))
  · exact (Category.id_comp _).symm
  · change RF.map ((δD r₁).app M.obj) ≫ (RF.commShiftIso (1 : ℤ)).hom.app _ =
      inv ((ζ adj r₂ β).app M.obj) ≫ (ζ adj r₂ β).app M.obj ≫ RF.map ((δD r₁).app M.obj) ≫
        (RF.commShiftIso (1 : ℤ)).hom.app _
    rw [IsIso.inv_hom_id_assoc]
  · change (RF.map (-((NatTrans.mapDerivedCategory (kerι r₁)).app M.obj)⟦(1 : ℤ)⟧') ≫
        (RF.commShiftIso (1 : ℤ)).hom.app _) ≫ (𝟙 _)⟦(1 : ℤ)⟧' =
      (RF.commShiftIso (1 : ℤ)).hom.app _ ≫
        (-(RF.map ((NatTrans.mapDerivedCategory (kerι r₁)).app M.obj))⟦(1 : ℤ)⟧')
    have h3 := (RF.commShiftIso (1 : ℤ)).hom.naturality
      ((NatTrans.mapDerivedCategory (kerι r₁)).app M.obj)
    dsimp at h3
    refine (congrArg (_ ≫ ·) ((shiftFunctor (DerivedCategory 𝒜) (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans ?_)
    rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, h3]

section Unit

variable (O : 𝒜) (l : P₂.obj O ⟶ P₁.obj O)

-- The shifts of the given object.
abbrev EE (m : ℤ) : DerivedCategory 𝒜 := ((singleFunctor 𝒜 0).obj O)⟦m⟧

-- The comparison in degree zero.
def lam₀ : P₂.mapDerivedCategory.obj ((singleFunctor 𝒜 0).obj O) ⟶
    P₁.mapDerivedCategory.obj ((singleFunctor 𝒜 0).obj O) :=
  (P₂.mapDerivedCategorySingleFunctor 0).hom.app O ≫ (singleFunctor ℬ 0).map l ≫
    (P₁.mapDerivedCategorySingleFunctor 0).inv.app O

-- The comparison in every degree.
def lam (m : ℤ) : P₂.mapDerivedCategory.obj (EE O m) ⟶ P₁.mapDerivedCategory.obj (EE O m) :=
  (P₂.mapDerivedCategory.commShiftIso m).hom.app _ ≫ (lam₀ O l)⟦m⟧' ≫
    (P₁.mapDerivedCategory.commShiftIso m).inv.app _

omit [IsGrothendieckAbelian.{w} ℬ] hr in
lemma lam₀_r (hl : l ≫ r₁.app O = r₂.app O) :
    lam₀ O l ≫ (NatTrans.mapDerivedCategory r₁).app ((singleFunctor 𝒜 0).obj O) =
      (NatTrans.mapDerivedCategory r₂).app ((singleFunctor 𝒜 0).obj O) := by
  rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj, lam₀, ← hl]
  simp

omit [IsGrothendieckAbelian.{w} ℬ] hr in
lemma lam_r (hl : l ≫ r₁.app O = r₂.app O) (m : ℤ) :
    lam O l m ≫ (NatTrans.mapDerivedCategory r₁).app (EE O m) =
      (NatTrans.mapDerivedCategory r₂).app (EE O m) := by
  rw [NatTrans.app_shift (NatTrans.mapDerivedCategory r₁) m,
    NatTrans.app_shift (NatTrans.mapDerivedCategory r₂) m, ← lam₀_r r₁ r₂ O l hl, lam]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]

-- The scalar maps.
def uu (m : ℤ) : EE O m ⟶ RF.obj (P₁.mapDerivedCategory.obj (EE O m)) :=
  (adjD adj β).homEquiv _ _ (lam O l m)

omit hr [RF.CommShift ℤ] in
lemma uu_cc (hl : l ≫ r₁.app O = r₂.app O) (m : ℤ) (hm : J (EE O m)) :
    uu adj β O l m ≫ (cc adj r₁ r₂ β J hζ).app ⟨EE O m, hm⟩ = 𝟙 (EE O m) := by
  have := hζ _ hm
  change _ ≫ RF.map _ ≫ inv ((ζ adj r₂ β).app (EE O m)) = _
  rw [uu, ← Category.assoc, ← Adjunction.homEquiv_naturality_right, lam_r r₁ r₂ O l hl, ← ζ_app,
    IsIso.hom_inv_id]

end Unit

omit [IsGrothendieckAbelian.{w} ℬ] [PreservesFiniteColimits D₀] in
-- The twist is triangulated.
lemma exists_triangle_TT [RF.IsTriangulated] {T' : Triangle (DerivedCategory 𝒜)}
    (hT : T' ∈ distTriang _) : ∃ h, Triangle.mk ((TT₀ r₁ (RF := RF)).map T'.mor₁)
      ((TT₀ r₁ (RF := RF)).map T'.mor₂) h ∈ distTriang _ := by
  exact exists_shift (((kerF r₁).mapDerivedCategory ⋙ RF).map_distinguished _ hT)

end

end MathlibExt.TwistTriangle
