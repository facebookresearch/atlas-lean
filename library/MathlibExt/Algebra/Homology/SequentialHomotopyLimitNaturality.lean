/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitCoefficients

import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone

/-!
# Naturality of coefficient transport on the actual shifted-cone holim

The native cone projections determine every map to a cone. Their actual
formulas reduce coefficient naturality to the existing product-comparison
square. This applies to infinite towers without a product-preservation
premise. Preservation is needed only for the previously earned isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

namespace mappingCone

variable {K L K' L' : CochainComplex C ℤ} (f : K ⟶ L) (g : K' ⟶ L')
  (α : Arrow.mk f ⟶ Arrow.mk g)

/-- The actual arrow-induced cone map commutes with the first native projection. -/
@[reassoc]
theorem mapArrowHom_first (i j : ℤ) (hij : i + 1 = j) :
    (homotopyCofiber.mapArrowHom f g (fun n => ⟨n - 1, by
      change n - 1 + 1 = n
      omega⟩) α).f i ≫
        (fst g).1.v i j hij = (fst f).1.v i j hij ≫ α.left.f j := by
  let H : ∀ n : ℤ, ∃ k, (ComplexShape.up ℤ).Rel k n := fun n => ⟨n - 1, by
    change n - 1 + 1 = n
    omega⟩
  have h : homotopyCofiber.mapArrowHom f g H α =
      mappingCone.map f g α.left α.right α.w.symm :=
    homotopyCofiber.mapArrowHom_eq_mappingCone_map H α
  have hp : (mappingCone.map f g α.left α.right α.w.symm).f i ≫ (fst g).1.v i j hij =
      (fst f).1.v i j hij ≫ α.left.f j := by
    simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i j hij, Category.assoc]
  exact (congrArg (fun m : mappingCone f ⟶ mappingCone g => m.f i ≫ (fst g).1.v i j hij) h).trans hp

/-- The actual arrow-induced cone map commutes with the second native projection. -/
@[reassoc]
theorem mapArrowHom_second (i : ℤ) :
    (homotopyCofiber.mapArrowHom f g (fun n => ⟨n - 1, by
      change n - 1 + 1 = n
      omega⟩) α).f i ≫
        (snd g).v i i (add_zero i) = (snd f).v i i (add_zero i) ≫ α.right.f i := by
  let H : ∀ n : ℤ, ∃ k, (ComplexShape.up ℤ).Rel k n := fun n => ⟨n - 1, by
    change n - 1 + 1 = n
    omega⟩
  have h : homotopyCofiber.mapArrowHom f g H α =
      mappingCone.map f g α.left α.right α.w.symm :=
    homotopyCofiber.mapArrowHom_eq_mappingCone_map H α
  have hp : (mappingCone.map f g α.left α.right α.w.symm).f i ≫ (snd g).v i i (add_zero i) =
      (snd f).v i i (add_zero i) ≫ α.right.f i := by
    simp [mappingCone.map, mappingCone.desc_f _ _ _ _ i (i + 1) rfl, Category.assoc]
  exact (congrArg (fun m : mappingCone f ⟶ mappingCone g =>
    m.f i ≫ (snd g).v i i (add_zero i)) h).trans hp

variable (Φ : C ⥤ D) [Φ.Additive]

/-- The native additive cone comparison sends its first projection to the mapped projection. -/
@[reassoc]
theorem mapHomologicalComplexIso_first (i j : ℤ) (hij : i + 1 = j) :
    (mapHomologicalComplexIso f Φ).hom.f i ≫
        (fst ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).1.v i j hij =
      Φ.map ((fst f).1.v i j hij) := by
  change (mapHomologicalComplexXIso f Φ i).hom ≫ _ = _
  rw [mapHomologicalComplexXIso_eq f Φ i j hij]
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc,
    inl_v_fst_v, inr_f_fst_v, comp_zero, add_zero]
  exact Category.comp_id (Φ.map ((fst f).1.v i j hij))

/-- The second projection also uses the actual native additive cone comparison. -/
@[reassoc]
theorem mapHomologicalComplexIso_second (i : ℤ) :
    (mapHomologicalComplexIso f Φ).hom.f i ≫
        (snd ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)).v i i (add_zero i) =
      Φ.map ((snd f).v i i (add_zero i)) := by
  change (mapHomologicalComplexXIso f Φ i).hom ≫ _ = _
  rw [mapHomologicalComplexXIso_eq f Φ i (i + 1) rfl]
  simp only [mapHomologicalComplexXIso'_hom, Preadditive.add_comp, Category.assoc,
    inl_v_snd_v, inr_f_snd_v, comp_zero, zero_add]
  exact Category.comp_id (Φ.map ((snd f).v i i (add_zero i)))

end mappingCone

variable [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts (CochainComplex D ℤ)] (Φ : C ⥤ D) [Φ.Additive]

/-- Strict tower maps commute with the first actual cone projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeMap_first
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B)
    (i j : ℤ) (hij : i + 1 = j) :
    (sequentialHomotopyLimitConeMap α).f i ≫
        (mappingCone.fst (sequentialDifference B)).1.v i j hij =
      (mappingCone.fst (sequentialDifference A)).1.v i j hij ≫ (sequentialProductMap α).f j := by
  let a : Arrow.mk (sequentialDifference A) ⟶ Arrow.mk (sequentialDifference B) :=
    sequentialDifferenceArrowMap α
  exact mappingCone.mapArrowHom_first (sequentialDifference A) (sequentialDifference B) a i j hij

/-- Strict tower maps commute with the second actual cone projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeMap_second
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) (i : ℤ) :
    (sequentialHomotopyLimitConeMap α).f i ≫
        (mappingCone.snd (sequentialDifference B)).v i i (add_zero i) =
      (mappingCone.snd (sequentialDifference A)).v i i (add_zero i) ≫
        (sequentialProductMap α).f i := by
  let a : Arrow.mk (sequentialDifference A) ⟶ Arrow.mk (sequentialDifference B) :=
    sequentialDifferenceArrowMap α
  exact mappingCone.mapArrowHom_second (sequentialDifference A) (sequentialDifference B) a i

/-- The coefficient cone map has the actual product comparison in its first projection. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_first
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    (sequentialHomotopyLimitConeCoefficientMap Φ A).f i ≫
        (mappingCone.fst
          (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))).1.v i j hij =
      Φ.map ((mappingCone.fst (sequentialDifference A)).1.v i j hij) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n => A.obj (Opposite.op n))).f j := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let f := sequentialDifference A
  let g := F.map f
  let h := sequentialDifference (A ⋙ F)
  let e : F.obj (sequentialHomotopyLimitCone A) ⟶ mappingCone g :=
    (mappingCone.mapHomologicalComplexIso f Φ).hom
  let a : Arrow.mk g ⟶ Arrow.mk h := sequentialCoefficientDifferenceArrow Φ A
  let k : mappingCone g ⟶ sequentialHomotopyLimitCone (A ⋙ F) :=
    homotopyCofiber.mapArrowHom g h (fun n => ⟨n - 1, by
      change n - 1 + 1 = n
      omega⟩) a
  let c : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
    piComparison F (fun n : ℕ => A.obj (Opposite.op n))
  let p : (sequentialHomotopyLimitCone (A ⋙ F)).X i ⟶ (sequentialProduct (A ⋙ F)).X j :=
    (mappingCone.fst h).1.v i j hij
  let q : (mappingCone g).X i ⟶ (F.obj (sequentialProduct A)).X j :=
    (mappingCone.fst g).1.v i j hij
  have hp : k.f i ≫ p = q ≫ c.f j :=
    mappingCone.mapArrowHom_first g h a i j hij
  have hq : e.f i ≫ q = Φ.map ((mappingCone.fst f).1.v i j hij) :=
    mappingCone.mapHomologicalComplexIso_first f Φ i j hij
  calc
    _ = (e.f i ≫ k.f i) ≫ p := congrArg (fun m => m ≫ p) (HomologicalComplex.comp_f e k i)
    _ = e.f i ≫ (k.f i ≫ p) := Category.assoc _ _ _
    _ = e.f i ≫ (q ≫ c.f j) := congrArg (fun m => e.f i ≫ m) hp
    _ = (e.f i ≫ q) ≫ c.f j := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m => m ≫ c.f j) hq

/-- The second projection uses the same actual product comparison in its own degree. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_second
    (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimitConeCoefficientMap Φ A).f i ≫
        (mappingCone.snd
          (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))).v i i
            (add_zero i) =
      Φ.map ((mappingCone.snd (sequentialDifference A)).v i i (add_zero i)) ≫
        (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n => A.obj (Opposite.op n))).f i := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let f := sequentialDifference A
  let g := F.map f
  let h := sequentialDifference (A ⋙ F)
  let e : F.obj (sequentialHomotopyLimitCone A) ⟶ mappingCone g :=
    (mappingCone.mapHomologicalComplexIso f Φ).hom
  let a : Arrow.mk g ⟶ Arrow.mk h := sequentialCoefficientDifferenceArrow Φ A
  let k : mappingCone g ⟶ sequentialHomotopyLimitCone (A ⋙ F) :=
    homotopyCofiber.mapArrowHom g h (fun n => ⟨n - 1, by
      change n - 1 + 1 = n
      omega⟩) a
  let c : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
    piComparison F (fun n : ℕ => A.obj (Opposite.op n))
  let p : (sequentialHomotopyLimitCone (A ⋙ F)).X i ⟶ (sequentialProduct (A ⋙ F)).X i :=
    (mappingCone.snd h).v i i (add_zero i)
  let q : (mappingCone g).X i ⟶ (F.obj (sequentialProduct A)).X i :=
    (mappingCone.snd g).v i i (add_zero i)
  have hp : k.f i ≫ p = q ≫ c.f i :=
    mappingCone.mapArrowHom_second g h a i
  have hq : e.f i ≫ q = Φ.map ((mappingCone.snd f).v i i (add_zero i)) :=
    mappingCone.mapHomologicalComplexIso_second f Φ i
  calc
    _ = (e.f i ≫ k.f i) ≫ p := congrArg (fun m => m ≫ p) (HomologicalComplex.comp_f e k i)
    _ = e.f i ≫ (k.f i ≫ p) := Category.assoc _ _ _
    _ = e.f i ≫ (q ≫ c.f i) := congrArg (fun m => e.f i ≫ m) hp
    _ = (e.f i ≫ q) ≫ c.f i := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m => m ≫ c.f i) hq

/-- Coefficient transport is natural on actual strict tower maps, with no preservation premise. -/
@[reassoc]
theorem sequentialHomotopyLimitConeCoefficientMap_naturality
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialHomotopyLimitConeMap α) ≫
        sequentialHomotopyLimitConeCoefficientMap Φ B =
      sequentialHomotopyLimitConeCoefficientMap Φ A ≫
        sequentialHomotopyLimitConeMap
          (Functor.whiskerRight α (Φ.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let αF : A ⋙ F ⟶ B ⋙ F := Functor.whiskerRight α F
  let f : sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone B :=
    sequentialHomotopyLimitConeMap α
  let g : sequentialHomotopyLimitCone (A ⋙ F) ⟶ sequentialHomotopyLimitCone (B ⋙ F) :=
    sequentialHomotopyLimitConeMap αF
  let cA : F.obj (sequentialHomotopyLimitCone A) ⟶ sequentialHomotopyLimitCone (A ⋙ F) :=
    sequentialHomotopyLimitConeCoefficientMap Φ A
  let cB : F.obj (sequentialHomotopyLimitCone B) ⟶ sequentialHomotopyLimitCone (B ⋙ F) :=
    sequentialHomotopyLimitConeCoefficientMap Φ B
  let a := sequentialProductMap α
  let b := sequentialProductMap αF
  let pA : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) :=
    piComparison F (fun n : ℕ => A.obj (Opposite.op n))
  let pB : F.obj (sequentialProduct B) ⟶ sequentialProduct (B ⋙ F) :=
    piComparison F (fun n : ℕ => B.obj (Opposite.op n))
  have productSquare (j : ℤ) : Φ.map (a.f j) ≫ pB.f j = pA.f j ≫ b.f j := by
    have h := congrArg (fun t => t.f j) (sequentialProductMap_piComparison F α)
    simp only [HomologicalComplex.comp_f] at h
    exact h
  apply HomologicalComplex.hom_ext
  intro i
  have project (j : ℤ)
      (uA : (sequentialHomotopyLimitCone A).X i ⟶ (sequentialProduct A).X j)
      (uB : (sequentialHomotopyLimitCone B).X i ⟶ (sequentialProduct B).X j)
      (vA : (sequentialHomotopyLimitCone (A ⋙ F)).X i ⟶ (sequentialProduct (A ⋙ F)).X j)
      (vB : (sequentialHomotopyLimitCone (B ⋙ F)).X i ⟶ (sequentialProduct (B ⋙ F)).X j)
      (hf : f.f i ≫ uB = uA ≫ a.f j) (hg : g.f i ≫ vB = vA ≫ b.f j)
      (hA : cA.f i ≫ vA = Φ.map uA ≫ pA.f j) (hB : cB.f i ≫ vB = Φ.map uB ≫ pB.f j) :
      (F.map f ≫ cB).f i ≫ vB = (cA ≫ g).f i ≫ vB := by
    have fm : (F.map f).f i = Φ.map (f.f i) := rfl
    calc
      _ = ((F.map f).f i ≫ cB.f i) ≫ vB :=
        congrArg (fun m => m ≫ vB) (HomologicalComplex.comp_f (F.map f) cB i)
      _ = (Φ.map (f.f i) ≫ cB.f i) ≫ vB := congrArg (fun m => (m ≫ cB.f i) ≫ vB) fm
      _ = Φ.map (f.f i) ≫ (cB.f i ≫ vB) := Category.assoc _ _ _
      _ = Φ.map (f.f i) ≫ (Φ.map uB ≫ pB.f j) := congrArg (fun m => Φ.map (f.f i) ≫ m) hB
      _ = (Φ.map (f.f i) ≫ Φ.map uB) ≫ pB.f j := (Category.assoc _ _ _).symm
      _ = Φ.map (f.f i ≫ uB) ≫ pB.f j :=
        congrArg (fun m => m ≫ pB.f j) (Φ.map_comp (f.f i) uB).symm
      _ = Φ.map (uA ≫ a.f j) ≫ pB.f j := congrArg (fun m => Φ.map m ≫ pB.f j) hf
      _ = (Φ.map uA ≫ Φ.map (a.f j)) ≫ pB.f j :=
        congrArg (fun m => m ≫ pB.f j) (Φ.map_comp uA (a.f j))
      _ = Φ.map uA ≫ (Φ.map (a.f j) ≫ pB.f j) := Category.assoc _ _ _
      _ = Φ.map uA ≫ (pA.f j ≫ b.f j) := congrArg (fun m => Φ.map uA ≫ m) (productSquare j)
      _ = (Φ.map uA ≫ pA.f j) ≫ b.f j := (Category.assoc _ _ _).symm
      _ = (cA.f i ≫ vA) ≫ b.f j := congrArg (fun m => m ≫ b.f j) hA.symm
      _ = cA.f i ≫ (vA ≫ b.f j) := Category.assoc _ _ _
      _ = cA.f i ≫ (g.f i ≫ vB) := congrArg (fun m => cA.f i ≫ m) hg.symm
      _ = (cA.f i ≫ g.f i) ≫ vB := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun m => m ≫ vB) (HomologicalComplex.comp_f cA g i).symm
  apply (mappingCone.ext_to_iff (sequentialDifference (B ⋙ F)) i (i + 1) rfl _ _).2
  constructor
  · exact project (i + 1)
      ((mappingCone.fst (sequentialDifference A)).1.v i (i + 1) rfl)
      ((mappingCone.fst (sequentialDifference B)).1.v i (i + 1) rfl)
      ((mappingCone.fst (sequentialDifference (A ⋙ F))).1.v i (i + 1) rfl)
      ((mappingCone.fst (sequentialDifference (B ⋙ F))).1.v i (i + 1) rfl)
      (sequentialHomotopyLimitConeMap_first α i (i + 1) rfl)
      (sequentialHomotopyLimitConeMap_first αF i (i + 1) rfl)
      (sequentialHomotopyLimitConeCoefficientMap_first Φ A i (i + 1) rfl)
      (sequentialHomotopyLimitConeCoefficientMap_first Φ B i (i + 1) rfl)
  · exact project i
      ((mappingCone.snd (sequentialDifference A)).v i i (add_zero i))
      ((mappingCone.snd (sequentialDifference B)).v i i (add_zero i))
      ((mappingCone.snd (sequentialDifference (A ⋙ F))).v i i (add_zero i))
      ((mappingCone.snd (sequentialDifference (B ⋙ F))).v i i (add_zero i))
      (sequentialHomotopyLimitConeMap_second α i) (sequentialHomotopyLimitConeMap_second αF i)
      (sequentialHomotopyLimitConeCoefficientMap_second Φ A i)
      (sequentialHomotopyLimitConeCoefficientMap_second Φ B i)

/-- The naturality square remains a square of the actual shifted-cone holim chain maps. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_naturality
    {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialHomotopyLimitMap α) ≫
        sequentialHomotopyLimitCoefficientMap Φ B =
      sequentialHomotopyLimitCoefficientMap Φ A ≫
        sequentialHomotopyLimitMap
          (Functor.whiskerRight α (Φ.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
    Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let αF : A ⋙ F ⟶ B ⋙ F := Functor.whiskerRight α F
  let f : sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone B :=
    sequentialHomotopyLimitConeMap α
  let g : sequentialHomotopyLimitCone (A ⋙ F) ⟶ sequentialHomotopyLimitCone (B ⋙ F) :=
    sequentialHomotopyLimitConeMap αF
  let cA : F.obj (sequentialHomotopyLimitCone A) ⟶ sequentialHomotopyLimitCone (A ⋙ F) :=
    sequentialHomotopyLimitConeCoefficientMap Φ A
  let cB : F.obj (sequentialHomotopyLimitCone B) ⟶ sequentialHomotopyLimitCone (B ⋙ F) :=
    sequentialHomotopyLimitConeCoefficientMap Φ B
  let SC : CochainComplex C ℤ ⥤ CochainComplex C ℤ := CochainComplex.shiftFunctor C (-1)
  let SD : CochainComplex D ℤ ⥤ CochainComplex D ℤ := CochainComplex.shiftFunctor D (-1)
  let uA : F.obj (SC.obj (sequentialHomotopyLimitCone A)) ⟶
      SD.obj (F.obj (sequentialHomotopyLimitCone A)) :=
    (F.commShiftIso (-1 : ℤ)).hom.app (sequentialHomotopyLimitCone A)
  let uB : F.obj (SC.obj (sequentialHomotopyLimitCone B)) ⟶
      SD.obj (F.obj (sequentialHomotopyLimitCone B)) :=
    (F.commShiftIso (-1 : ℤ)).hom.app (sequentialHomotopyLimitCone B)
  have hshift : F.map (SC.map f) ≫ uB = uA ≫ SD.map (F.map f) :=
    F.commShiftIso_hom_naturality f (-1 : ℤ)
  have hcone : F.map f ≫ cB = cA ≫ g :=
    sequentialHomotopyLimitConeCoefficientMap_naturality Φ α
  change F.map (SC.map f) ≫ (uB ≫ SD.map cB) = (uA ≫ SD.map cA) ≫ SD.map g
  calc
    _ = (F.map (SC.map f) ≫ uB) ≫ SD.map cB := (Category.assoc _ _ _).symm
    _ = (uA ≫ SD.map (F.map f)) ≫ SD.map cB := congrArg (fun m => m ≫ SD.map cB) hshift
    _ = uA ≫ (SD.map (F.map f) ≫ SD.map cB) := Category.assoc _ _ _
    _ = uA ≫ SD.map (F.map f ≫ cB) :=
      congrArg (fun m => uA ≫ m) (SD.map_comp (F.map f) cB).symm
    _ = uA ≫ SD.map (cA ≫ g) := congrArg (fun m => uA ≫ SD.map m) hcone
    _ = uA ≫ (SD.map cA ≫ SD.map g) := congrArg (fun m => uA ≫ m) (SD.map_comp cA g)
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual generic coefficient comparison is a natural transformation of holim functors. -/
def sequentialHomotopyLimitCoefficientNatTrans :
    sequentialHomotopyLimitFunctor (C := C) ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (Functor.whiskeringRight ℕᵒᵖ (CochainComplex C ℤ) (CochainComplex D ℤ)).obj
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          sequentialHomotopyLimitFunctor (C := D) where
  app := sequentialHomotopyLimitCoefficientMap Φ
  naturality := by
    intro A B α
    exact sequentialHomotopyLimitCoefficientMap_naturality Φ (A := A) (B := B) α

end CochainComplex
