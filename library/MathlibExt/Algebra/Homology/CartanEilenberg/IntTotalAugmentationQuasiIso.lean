/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public import MathlibExt.Algebra.Homology.Embedding.DownNatToIntShift
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public meta import Mathlib.Tactic

/-!
# Quasi-isomorphism of the original integer CE total augmentation

The original augmentation gives a bicomplex map to the original complex
placed in resolution degree zero. An actual termwise lower bound on the original complex,
together with the recorded resolution-degree vanishing, gives an explicit
finite set containing every nonzero entry on a fixed total diagonal. The signed
restricted total reconstructs the original total, and its earned column
quasi-isomorphisms certify the original stored total augmentation.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Multiply every differential of a nonnegative chain complex by an integer unit.
Objects and components of chain maps are retained. -/
def differentialUnitFunctorNat (s : ℤˣ) : ChainComplex C ℕ ⥤ ChainComplex C ℕ where
  obj K :=
    { X := K.X
      d := fun i j => s • K.d i j
      shape := fun i j hij => by rw [K.shape i j hij, smul_zero]
      d_comp_d' := fun i j k _ _ => by
        simp only [Linear.units_smul_comp, Linear.comp_units_smul,
          HomologicalComplex.d_comp_d, smul_zero] }
  map φ :=
    { f := φ.f
      comm' := fun i j _ => by
        change φ.f i ≫ (s • _) = (s • _) ≫ φ.f j
        rw [Linear.comp_units_smul, Linear.units_smul_comp, φ.comm i j] }
  map_id K := by ext q; rfl
  map_comp φ ψ := by ext q; rfl

instance differentialUnitFunctorNat_additive (s : ℤˣ) :
    (differentialUnitFunctorNat C s).Additive where
  map_add {K L φ ψ} := by ext q; rfl

/-- Multiplication by `s ^ q` in degree `q` removes the constant differential unit. -/
def differentialUnitIsoNat (s : ℤˣ) : differentialUnitFunctorNat C s ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun q => s ^ q • Iso.refl (K.X q))
      (fun i j hij => by
        change j + 1 = i at hij
        subst i
        change (s ^ (j + 1) • 𝟙 _) ≫ K.d (j + 1) j =
          (s • K.d (j + 1) j) ≫ (s ^ j • 𝟙 _)
        simp only [Linear.units_smul_comp, Linear.comp_units_smul,
          Category.id_comp, Category.comp_id, smul_smul, pow_succ, mul_comm]))
    (fun φ => by
      ext q
      change φ.f q ≫ (s ^ q • 𝟙 _) = (s ^ q • 𝟙 _) ≫ φ.f q
      rw [Linear.comp_units_smul, Linear.units_smul_comp,
        Category.comp_id, Category.id_comp])

end HomologicalComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The original complex as a bicomplex concentrated in resolution degree zero. -/
def resolutionZeroTarget (A : ChainComplex C ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip
    ((HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℤ) 0).obj A)

/-- The map to the singleton complex in resolution degree zero is induced by
the stored row augmentation `Q.aug`; its other resolution coordinates are zero.
The recorded vertical zero law supplies the required chain-map square. -/
def resolutionRowAugmentation : Q.bicomplex.flip ⟶
    (HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℤ) 0).obj A :=
  HomologicalComplex.mkHomToSingle Q.aug (by
    intro i hi
    change 1 = i at hi
    subst i
    exact Q.verticalMap_aug)

/-- Flip the actual row augmentation back into the original bicomplex coordinates. -/
def augmentationBicomplexMap : Q.bicomplex ⟶ resolutionZeroTarget A :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map
    Q.resolutionRowAugmentation

/-- At resolution degree zero the new bicomplex map is exactly the
original augmentation, through the native singleton getter. -/
theorem augmentationBicomplexMap_colZero :
    colZeroMap Q.augmentationBicomplexMap ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom = Q.aug := by
  change Q.resolutionRowAugmentation.f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom = Q.aug
  rw [resolutionRowAugmentation, HomologicalComplex.mkHomToSingle_f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every nonzero resolution coordinate of the canonical target is zero. -/
theorem resolutionZeroTarget_cell_isZero (A : ChainComplex C ℤ)
    (p q : ℤ) (hq : q ≠ 0) : IsZero (((resolutionZeroTarget A).X p).X q) := by
  change IsZero ((HomologicalComplex.eval C (ComplexShape.down ℤ) p).obj
    (((HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℤ) 0).obj A).X q))
  exact (HomologicalComplex.eval C (ComplexShape.down ℤ) p).map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 A q hq)

private def resolutionZeroRowIso (A : ChainComplex C ℤ) :
    (resolutionZeroTarget A).flip.X 0 ≅ A :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A

private theorem resolutionZeroTarget_vertical_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((resolutionZeroTarget A).X p).d 1 0 ≫ (resolutionZeroRowIso A).hom.f p = 0 := by
  change (((HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℤ) 0).obj A).d
    1 0).f p ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom.f p = 0
  rw [HomologicalComplex.single_obj_d, HomologicalComplex.zero_f, zero_comp]

private def resolutionZeroColumnZeroIso (A : ChainComplex C ℤ) (p : ℤ) :
    (colCx (resolutionZeroTarget A) p).X 0 ≅ A.X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A)

private def resolutionZeroCellIso (A : ChainComplex C ℤ) (p : ℤ) :
    ((resolutionZeroTarget A).X p).X 0 ≅ A.X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A)

private def resolutionZeroColumnNatAugmentation (A : ChainComplex C ℤ) (p : ℤ) :
    colCx (resolutionZeroTarget A) p ⟶ (ChainComplex.single₀ C).obj (A.X p) :=
  (ChainComplex.toSingle₀Equiv (colCx (resolutionZeroTarget A) p) (A.X p)).symm
    ⟨(resolutionZeroColumnZeroIso A p).hom, by
      change (((HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℤ) 0).obj A).d
        1 0).f p ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom.f p = 0
      rw [HomologicalComplex.single_obj_d, HomologicalComplex.zero_f, zero_comp]⟩

private theorem resolutionZeroColumnNatAugmentation_f_zero
    (A : ChainComplex C ℤ) (p : ℤ) :
    (resolutionZeroColumnNatAugmentation A p).f 0 =
      (resolutionZeroColumnZeroIso A p).hom :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private theorem isIso_resolutionZeroColumnNatAugmentation
    (A : ChainComplex C ℤ) (p : ℤ) :
    IsIso (resolutionZeroColumnNatAugmentation A p) := by
  let _ : ∀ q : ℕ, IsIso ((resolutionZeroColumnNatAugmentation A p).f q) := fun q => by
    cases q with
    | zero =>
        rw [resolutionZeroColumnNatAugmentation_f_zero]
        exact (resolutionZeroColumnZeroIso A p).isIso_hom
    | succ q =>
        exact IsZero.isIso
          (resolutionZeroTarget_cell_isZero A p ((q + 1 : ℕ) : ℤ) (by omega))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
            (A.X p) (q + 1) (Nat.succ_ne_zero q)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Restricting the actual bicomplex augmentation to a nonnegative column
gives a quasi-isomorphism, through the earned column resolution. -/
theorem quasiIso_restricted_augmentationBicomplexMap_column (p : ℤ) :
    QuasiIso (HomologicalComplex.restrictionMap (Q.augmentationBicomplexMap.f p)
      ComplexShape.embeddingDownNatToInt) := by
  let φ : colCx Q.bicomplex p ⟶ colCx (resolutionZeroTarget A) p :=
    HomologicalComplex.restrictionMap (Q.augmentationBicomplexMap.f p)
      ComplexShape.embeddingDownNatToInt
  let _ : IsIso (resolutionZeroColumnNatAugmentation A p) :=
    isIso_resolutionZeroColumnNatAugmentation A p
  let _ : QuasiIso (resolutionZeroColumnNatAugmentation A p) := quasiIso_of_isIso _
  have h : φ ≫ resolutionZeroColumnNatAugmentation A p = Q.columnAugmentation p := by
    apply (ChainComplex.toSingle₀Equiv (colCx Q.bicomplex p) (A.X p)).injective
    apply Subtype.ext
    change (φ ≫ resolutionZeroColumnNatAugmentation A p).f 0 =
      (Q.columnAugmentation p).f 0
    rw [HomologicalComplex.comp_f, resolutionZeroColumnNatAugmentation_f_zero,
      Q.columnAugmentation_f_zero]
    change (colZeroMap Q.augmentationBicomplexMap ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom).f p = Q.aug.f p
    exact HomologicalComplex.congr_hom Q.augmentationBicomplexMap_colZero p
  let _ : QuasiIso (φ ≫ resolutionZeroColumnNatAugmentation A p) := by
    rw [h]
    exact Q.quasiIso_columnAugmentation p
  exact quasiIso_of_comp_right φ (resolutionZeroColumnNatAugmentation A p)

/-- The actual augmentation is a quasi-isomorphism on every full integer
column. Negative resolution degrees are zero in the recorded CE model. -/
theorem quasiIso_augmentationBicomplexMap_column (p : ℤ) :
    QuasiIso (Q.augmentationBicomplexMap.f p) := by
  let e := ComplexShape.embeddingDownNatToInt
  let _ : (Q.bicomplex.X p).IsStrictlySupported e :=
    ⟨fun q hq => Q.vanishes p q
      ((ComplexShape.notMem_range_embeddingDownNatToInt_iff q).1 hq)⟩
  let _ : ((resolutionZeroTarget A).X p).IsStrictlySupported e :=
    ⟨fun q hq => resolutionZeroTarget_cell_isZero A p q (by
      have hneg := (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).1 hq
      omega)⟩
  let φ := Q.augmentationBicomplexMap.f p
  let _ : QuasiIso (HomologicalComplex.restrictionMap φ e) :=
    Q.quasiIso_restricted_augmentationBicomplexMap_column p
  let _ : QuasiIso (HomologicalComplex.stupidTruncMap φ e) := by
    change QuasiIso (HomologicalComplex.extendMap
      (HomologicalComplex.restrictionMap φ e) e)
    infer_instance
  have h : QuasiIso
      ((HomologicalComplex.restrictExtendIsoOfIsStrictlySupported
        (Q.bicomplex.X p) e).hom ≫ φ) := by
    rw [← HomologicalComplex.restrictExtendIsoOfIsStrictlySupported_hom_naturality e φ]
    infer_instance
  let _ : QuasiIso
      ((HomologicalComplex.restrictExtendIsoOfIsStrictlySupported
        (Q.bicomplex.X p) e).hom ≫ φ) := h
  exact quasiIso_of_comp_left
    (HomologicalComplex.restrictExtendIsoOfIsStrictlySupported (Q.bicomplex.X p) e).hom φ

/-- Restrict the actual grid to original degrees `b + ℕ` and nonnegative
resolution degrees. The original objects and both differentials are retained. -/
def boundedBicomplexFunctor (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) ⥤
      HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).mapHomologicalComplex
      (ComplexShape.down ℤ) ⋙
    ((ComplexShape.embeddingDownNatToIntShift b).restrictionFunctor (ChainComplex C ℕ))

/-- The actual CE augmentation on the restricted original grid. -/
def boundedAugmentationMap (b : ℤ) :
    (boundedBicomplexFunctor b).obj Q.bicomplex ⟶
      (boundedBicomplexFunctor b).obj (resolutionZeroTarget A) :=
  (boundedBicomplexFunctor b).map Q.augmentationBicomplexMap

/-- The earned column quasi-isomorphisms give a quasi-isomorphism on the
native first-quadrant total of the actual restricted augmentation. -/
theorem quasiIso_totalMap_boundedAugmentation (b : ℤ) :
    QuasiIso (HomologicalComplex₂.total.map (Q.boundedAugmentationMap b)
      (ComplexShape.down ℕ)) := by
  apply HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
  intro p
  change QuasiIso (HomologicalComplex.restrictionMap
    (Q.augmentationBicomplexMap.f (b + p)) ComplexShape.embeddingDownNatToInt)
  exact Q.quasiIso_restricted_augmentationBicomplexMap_column (b + p)

/-- The restricted grid with the actual integer-offset vertical sign.
Its native total differential agrees with the sign at original degree `b + p`. -/
def boundedSignedBicomplexFunctor (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) ⥤
      HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  boundedBicomplexFunctor b ⋙
    (HomologicalComplex.differentialUnitFunctorNat C
      ((ComplexShape.down ℤ).ε b)).mapHomologicalComplex (ComplexShape.down ℕ)

/-- The original augmentation on the signed restricted grid. -/
def boundedSignedAugmentationMap (b : ℤ) :
    (boundedSignedBicomplexFunctor b).obj Q.bicomplex ⟶
      (boundedSignedBicomplexFunctor b).obj (resolutionZeroTarget A) :=
  (boundedSignedBicomplexFunctor b).map Q.augmentationBicomplexMap

/-- The genuine column resolutions also give a total quasi-isomorphism with
the arbitrary integer-offset sign, via the explicit unit-removal isomorphism. -/
theorem quasiIso_totalMap_boundedSignedAugmentation (b : ℤ) :
    QuasiIso (HomologicalComplex₂.total.map (Q.boundedSignedAugmentationMap b)
      (ComplexShape.down ℕ)) := by
  apply HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
  intro p
  let φ := (Q.boundedAugmentationMap b).f p
  let s := (ComplexShape.down ℤ).ε b
  let F := HomologicalComplex.differentialUnitFunctorNat C s
  let e := HomologicalComplex.differentialUnitIsoNat C s
  have hφ : QuasiIso φ := by
    change QuasiIso (HomologicalComplex.restrictionMap
      (Q.augmentationBicomplexMap.f (b + p)) ComplexShape.embeddingDownNatToInt)
    exact Q.quasiIso_restricted_augmentationBicomplexMap_column (b + p)
  change QuasiIso (F.map φ)
  have hcomp : QuasiIso (F.map φ ≫ e.hom.app _) := by
    rw [e.hom.naturality φ]
    change QuasiIso (e.hom.app _ ≫ φ)
    exact quasiIso_comp (e.hom.app _) φ (hφ' := hφ)
  exact quasiIso_of_comp_right (F.map φ) (e.hom.app _) (hφφ' := hcomp)

/-- The restricted total's vertical sign is the sign at the original integer degree. -/
theorem boundedVerticalSign (b : ℤ) (p : ℕ) :
    (ComplexShape.down ℕ).ε p * (ComplexShape.down ℤ).ε b =
      (ComplexShape.down ℤ).ε (b + p) := by
  rw [ComplexShape.ε_add]
  have h : (ComplexShape.down ℤ).ε (p : ℤ) = (ComplexShape.down ℕ).ε p := by
    simp only [ComplexShape.ε_down_ℤ, ComplexShape.ε_down_ℕ,
      Int.negOnePow_def, zpow_natCast]
  rw [h, mul_comm]

/-- The signed restriction retains the original cell at `(b + p, q)`. -/
def boundedSignedCellIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (p q : ℕ) :
    (((boundedSignedBicomplexFunctor b).obj K).X p).X q ≅
      (K.X (b + p)).X q := Iso.refl _

private theorem boundedSignedCellIso_horizontal
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (p q : ℕ) :
    (((boundedSignedBicomplexFunctor b).obj K).d (p + 1) p).f q ≫
        (boundedSignedCellIso K b p q).hom =
      (boundedSignedCellIso K b (p + 1) q).hom ≫
        (K.d (b + (p + 1 : ℕ)) (b + p)).f q := by
  change (K.d (b + (p + 1 : ℕ)) (b + p)).f q ≫ 𝟙 _ =
    𝟙 _ ≫ (K.d (b + (p + 1 : ℕ)) (b + p)).f q
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem boundedSignedCellIso_vertical
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (p q : ℕ) :
    (((boundedSignedBicomplexFunctor b).obj K).X p).d (q + 1) q ≫
        (boundedSignedCellIso K b p q).hom =
      (boundedSignedCellIso K b p (q + 1)).hom ≫
        ((ComplexShape.down ℤ).ε b • (K.X (b + p)).d (q + 1 : ℕ) q) := by
  change ((ComplexShape.down ℤ).ε b • (K.X (b + p)).d (q + 1 : ℕ) q) ≫ 𝟙 _ =
    𝟙 _ ≫ ((ComplexShape.down ℤ).ε b • (K.X (b + p)).d (q + 1 : ℕ) q)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem boundedSignedCellIso_naturality
    {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L) (b : ℤ) (p q : ℕ) :
    (((boundedSignedBicomplexFunctor b).map φ).f p).f q ≫
        (boundedSignedCellIso L b p q).hom =
      (boundedSignedCellIso K b p q).hom ≫ (φ.f (b + p)).f q := by
  change (φ.f (b + p)).f q ≫ 𝟙 _ = 𝟙 _ ≫ (φ.f (b + p)).f q
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The signed nonnegative total coordinate in degree `n` maps to integer total
degree `b + n`. Its summand `(p,q)` maps to the original coordinate `(b + p,q)`
through the native cell identification and original total injection. -/
def boundedTotalXMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) [K.HasTotal (ComplexShape.down ℤ)] :
    (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).X n ⟶
      (K.total (ComplexShape.down ℤ)).X (b + n) :=
  ((boundedSignedBicomplexFunctor b).obj K).totalDesc (c₁₂ := ComplexShape.down ℕ)
    (fun p q hpq => (boundedSignedCellIso K b p q).hom ≫
      K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
      change p + q = n at hpq
      change (b + (p : ℤ)) + (q : ℤ) = b + n
      omega))

@[reassoc]
theorem ι_boundedTotalXMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n p q : ℕ) [K.HasTotal (ComplexShape.down ℤ)] (hpq : p + q = n) :
    ((boundedSignedBicomplexFunctor b).obj K).ιTotal (ComplexShape.down ℕ)
        p q n hpq ≫ boundedTotalXMap K b n =
      K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
        change (b + (p : ℤ)) + (q : ℤ) = b + n
        omega) := by
  unfold boundedTotalXMap
  have h := ((boundedSignedBicomplexFunctor b).obj K).ι_totalDesc
    (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n)
    (fun p q hpq => (boundedSignedCellIso K b p q).hom ≫
      K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
      change p + q = n at hpq
      change (b + (p : ℤ)) + (q : ℤ) = b + n
      omega)) p q hpq
  exact h.trans (by
    change (𝟙 ((K.X (b + p)).X (q : ℤ))) ≫ _ = _
    exact Category.id_comp _)

private theorem ι_boundedTotalXMap_coordinate
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n p q : ℕ) [K.HasTotal (ComplexShape.down ℤ)] (hpq : p + q = n) :
    ((boundedSignedBicomplexFunctor b).obj K).ιTotal (ComplexShape.down ℕ)
        p q n hpq ≫ boundedTotalXMap K b n =
      (boundedSignedCellIso K b p q).hom ≫
        K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
          change (b + (p : ℤ)) + (q : ℤ) = b + n
          omega) := by
  unfold boundedTotalXMap
  exact ((boundedSignedBicomplexFunctor b).obj K).ι_totalDesc
    (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n)
    (fun p q hpq => (boundedSignedCellIso K b p q).hom ≫
      K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
        change p + q = n at hpq
        change (b + (p : ℤ)) + (q : ℤ) = b + n
        omega)) p q hpq

private def boundedTotalXInverseLeg
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) (p q : ℤ) (hpq : p + q = b + n) :
    (K.X p).X q ⟶
      (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).X n :=
  if hp : p < b then 0 else if hq : q < 0 then 0 else
    (K.XXIsoOfEq _ _ _ (by omega : p = b + (p - b).toNat)
      (by omega : q = (q.toNat : ℤ))).hom ≫
        (boundedSignedCellIso K b (p - b).toNat q.toNat).inv ≫
        ((boundedSignedBicomplexFunctor b).obj K).ιTotal (ComplexShape.down ℕ)
          (p - b).toNat q.toNat n (by
            change (p - b).toNat + q.toNat = n
            omega)

private theorem boundedTotalXInverseLeg_at_range
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n p q : ℕ) (hpq : p + q = n) :
    boundedTotalXInverseLeg K b n (b + p) q (by omega) =
      (boundedSignedCellIso K b p q).inv ≫
        ((boundedSignedBicomplexFunctor b).obj K).ιTotal
          (ComplexShape.down ℕ) p q n hpq := by
  have h (r s : ℕ) (hr : r = p) (hs : s = q)
      (h₁ : b + (p : ℤ) = b + (r : ℤ)) (h₂ : (q : ℤ) = (s : ℤ))
      (h₃ : r + s = n) :
      (K.XXIsoOfEq C (ComplexShape.down ℤ) (ComplexShape.down ℤ) h₁ h₂).hom ≫
          (boundedSignedCellIso K b r s).inv ≫
          ((boundedSignedBicomplexFunctor b).obj K).ιTotal
            (ComplexShape.down ℕ) r s n h₃ =
        (boundedSignedCellIso K b p q).inv ≫
          ((boundedSignedBicomplexFunctor b).obj K).ιTotal
            (ComplexShape.down ℕ) p q n hpq := by
    subst r s
    rw [HomologicalComplex₂.XXIsoOfEq_rfl, Iso.refl_hom]
    exact Category.id_comp _
  unfold boundedTotalXInverseLeg
  rw [dite_eq_right (by omega : ¬ b + (p : ℤ) < b),
    dite_eq_right (by omega : ¬ (q : ℤ) < 0)]
  exact h (b + (p : ℤ) - b).toNat (q : ℤ).toNat
    (by omega) (by omega) (by omega) (by omega) (by omega)

private def boundedTotalXInverse
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) [K.HasTotal (ComplexShape.down ℤ)] :
    (K.total (ComplexShape.down ℤ)).X (b + n) ⟶
      (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).X n :=
  K.totalDesc (c₁₂ := ComplexShape.down ℤ) (boundedTotalXInverseLeg K b n)

private theorem boundedTotalXMap_comp_inverse
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) [K.HasTotal (ComplexShape.down ℤ)] :
    boundedTotalXMap K b n ≫ boundedTotalXInverse K b n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  calc
    _ = (((boundedSignedBicomplexFunctor b).obj K).ιTotal
        (ComplexShape.down ℕ) p q n hpq ≫ boundedTotalXMap K b n) ≫
          boundedTotalXInverse K b n := (Category.assoc _ _ _).symm
    _ = ((boundedSignedCellIso K b p q).hom ≫
        K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + n) (by
          change (b + (p : ℤ)) + (q : ℤ) = b + n
          omega)) ≫
          boundedTotalXInverse K b n := by
      exact congrArg (fun f => f ≫ boundedTotalXInverse K b n)
        (ι_boundedTotalXMap_coordinate K b n p q hpq)
    _ = (boundedSignedCellIso K b p q).hom ≫
        boundedTotalXInverseLeg K b n (b + p) q (by omega) := by
      exact (Category.assoc _ _ _).trans
        (congrArg (fun f => (boundedSignedCellIso K b p q).hom ≫ f)
          (K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ) (i₁₂ := b + n)
            (boundedTotalXInverseLeg K b n) (b + p) q (by
              change (b + (p : ℤ)) + (q : ℤ) = b + n
              omega)))
    _ = (boundedSignedCellIso K b p q).hom ≫
        (boundedSignedCellIso K b p q).inv ≫
          ((boundedSignedBicomplexFunctor b).obj K).ιTotal
            (ComplexShape.down ℕ) p q n hpq := by
      exact congrArg (fun f => (boundedSignedCellIso K b p q).hom ≫ f)
        (boundedTotalXInverseLeg_at_range K b n p q hpq)
    _ = ((boundedSignedBicomplexFunctor b).obj K).ιTotal
        (ComplexShape.down ℕ) p q n hpq := Iso.hom_inv_id_assoc _ _
    _ = _ := (Category.comp_id _).symm

private theorem boundedTotalXInverse_comp_map
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) :
    boundedTotalXInverse K b n ≫ boundedTotalXMap K b n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = b + n at hpq
  by_cases hp : p < b
  · exact (hBelow p q hp).eq_of_src _ _
  by_cases hq : q < 0
  · exact (hNeg p q hq).eq_of_src _ _
  rw [← Category.assoc]
  unfold boundedTotalXInverse
  rw [HomologicalComplex₂.ι_totalDesc]
  unfold boundedTotalXInverseLeg
  rw [dif_neg hp, dif_neg hq]
  simp only [Category.assoc]
  rw [ι_boundedTotalXMap_coordinate]
  simp only [Iso.inv_hom_id_assoc]
  rw [HomologicalComplex₂.XXIsoOfEq_hom_ιTotal, Category.comp_id]

/-- The explicit finite-support coordinate isomorphism between the signed
restricted total and the original total. Its two support conditions are actual
term vanishing; no homology or convergence statement is a premise. -/
def boundedTotalXIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (n : ℕ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) :
    (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).X n ≅
      (K.total (ComplexShape.down ℤ)).X (b + n) where
  hom := boundedTotalXMap K b n
  inv := K.totalDesc (c₁₂ := ComplexShape.down ℤ) (fun p q hpq =>
    if hp : p < b then 0 else if hq : q < 0 then 0 else
      (K.XXIsoOfEq _ _ _ (by omega : p = b + (p - b).toNat)
        (by omega : q = (q.toNat : ℤ))).hom ≫
          (boundedSignedCellIso K b (p - b).toNat q.toNat).inv ≫
          ((boundedSignedBicomplexFunctor b).obj K).ιTotal (ComplexShape.down ℕ)
            (p - b).toNat q.toNat n (by
              change (p - b).toNat + q.toNat = n
              change p + q = b + n at hpq
              omega))
  hom_inv_id := by
    exact CategoryTheory.CartanEilenbergResolutionInt.boundedTotalXMap_comp_inverse K b n
  inv_hom_id := by
    exact CategoryTheory.CartanEilenbergResolutionInt.boundedTotalXInverse_comp_map
      K b n hBelow hNeg

private theorem d₁_boundedTotalXMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (j p q : ℕ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hpq : p + q = j + 1) :
    ((boundedSignedBicomplexFunctor b).obj K).d₁ (ComplexShape.down ℕ) p q j ≫
        boundedTotalXMap K b j =
      (boundedSignedCellIso K b p q).hom ≫
        K.d₁ (ComplexShape.down ℤ) (b + p) q (b + j) := by
  let B := (boundedSignedBicomplexFunctor b).obj K
  cases p with
  | zero =>
      rw [B.d₁_eq_zero (ComplexShape.down ℕ) 0 q j (by
        intro h
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
        omega), zero_comp]
      have hd : (K.d (b + ((0 : ℕ) : ℤ)) (b + ((0 : ℕ) : ℤ) - 1)).f (q : ℤ) = 0 :=
        (hBelow (b + ((0 : ℕ) : ℤ) - 1) q (by omega)).eq_of_tgt _ _
      have htotal : K.d₁ (ComplexShape.down ℤ) (b + ((0 : ℕ) : ℤ)) q (b + j) = 0 := by
        rw [K.d₁_eq' (ComplexShape.down ℤ)
          (ComplexShape.down_mk (b + ((0 : ℕ) : ℤ))
            (b + ((0 : ℕ) : ℤ) - 1) (by omega)) q (b + j),
          hd, zero_comp, smul_zero]
      rw [htotal, comp_zero]
  | succ p =>
      have hNat : (ComplexShape.down ℕ).Rel (p + 1) p :=
        ComplexShape.down_mk _ _ rfl
      have hInt : (ComplexShape.down ℤ).Rel (b + (p + 1 : ℕ)) (b + p) :=
        ComplexShape.down_mk _ _ (by omega)
      have hn : p + q = j := by omega
      have hz : (b + (p : ℤ)) + (q : ℤ) = b + j := by omega
      rw [B.d₁_eq (ComplexShape.down ℕ) hNat q j hn,
        K.d₁_eq (ComplexShape.down ℤ) hInt q (b + j) hz]
      change ((1 : ℤˣ) • ((B.d (p + 1) p).f q ≫
          B.ιTotal (ComplexShape.down ℕ) p q j hn)) ≫ boundedTotalXMap K b j =
        (boundedSignedCellIso K b (p + 1) q).hom ≫
          ((1 : ℤˣ) • ((K.d (b + (p + 1 : ℕ)) (b + p)).f q ≫
            K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + j) hz))
      simp only [one_smul]
      rw [Category.assoc, ι_boundedTotalXMap_coordinate,
        ← Category.assoc, boundedSignedCellIso_horizontal, Category.assoc]

private theorem d₂_boundedTotalXMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (j p q : ℕ) [K.HasTotal (ComplexShape.down ℤ)]
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))
    (hpq : p + q = j + 1) :
    ((boundedSignedBicomplexFunctor b).obj K).d₂ (ComplexShape.down ℕ) p q j ≫
        boundedTotalXMap K b j =
      (boundedSignedCellIso K b p q).hom ≫
        K.d₂ (ComplexShape.down ℤ) (b + p) q (b + j) := by
  let B := (boundedSignedBicomplexFunctor b).obj K
  cases q with
  | zero =>
      rw [B.d₂_eq_zero (ComplexShape.down ℕ) p 0 j (by
        intro h
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
        omega), zero_comp]
      have hd : (K.X (b + p)).d ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1) = 0 :=
        (hNeg (b + p) (((0 : ℕ) : ℤ) - 1) (by omega)).eq_of_tgt _ _
      have htotal : K.d₂ (ComplexShape.down ℤ) (b + p) ((0 : ℕ) : ℤ) (b + j) = 0 := by
        rw [K.d₂_eq' (ComplexShape.down ℤ) (b + p)
          (ComplexShape.down_mk ((0 : ℕ) : ℤ)
            (((0 : ℕ) : ℤ) - 1) (by omega)) (b + j),
          hd, zero_comp, smul_zero]
      rw [htotal, comp_zero]
  | succ q =>
      have hNat : (ComplexShape.down ℕ).Rel (q + 1) q :=
        ComplexShape.down_mk _ _ rfl
      have hInt : (ComplexShape.down ℤ).Rel ((q + 1 : ℕ) : ℤ) (q : ℤ) :=
        ComplexShape.down_mk _ _ (by omega)
      have hn : p + q = j := by omega
      have hz : (b + (p : ℤ)) + (q : ℤ) = b + j := by omega
      rw [B.d₂_eq (ComplexShape.down ℕ) p hNat j hn,
        K.d₂_eq (ComplexShape.down ℤ) (b + p) hInt (b + j) hz]
      change ((ComplexShape.down ℕ).ε p • ((B.X p).d (q + 1) q ≫
          B.ιTotal (ComplexShape.down ℕ) p q j hn)) ≫ boundedTotalXMap K b j =
        (boundedSignedCellIso K b p (q + 1)).hom ≫
          ((ComplexShape.down ℤ).ε (b + p) •
            ((K.X (b + p)).d (q + 1 : ℕ) q ≫
              K.ιTotal (ComplexShape.down ℤ) (b + p) q (b + j) hz))
      rw [Linear.units_smul_comp, Category.assoc, ι_boundedTotalXMap_coordinate,
        ← Category.assoc, boundedSignedCellIso_vertical]
      simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
        smul_smul]
      rw [boundedVerticalSign]

/-- If every original grid cell `K(p,q)` vanishes for `p < b` or `q < 0`, the
finite-coordinate map commutes with both actual total differentials, including
the boundary and integer-offset sign. Both support hypotheses are on `K`. -/
theorem boundedTotalXMap_comm
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) (i j : ℕ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))
    (hij : (ComplexShape.down ℕ).Rel i j) :
    boundedTotalXMap K b i ≫ (K.total (ComplexShape.down ℤ)).d (b + i) (b + j) =
      (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).d i j ≫
        boundedTotalXMap K b j := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = i at hpq
  change j + 1 = i at hij
  have h : p + q = j + 1 := by omega
  rw [← Category.assoc, ι_boundedTotalXMap_coordinate]
  simp only [HomologicalComplex₂.total_d, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
  rw [d₁_boundedTotalXMap K b j p q hBelow h,
    d₂_boundedTotalXMap K b j p q hNeg h]

/-- If every original grid cell `K(p,q)` vanishes for `p < b` or `q < 0`, its
signed nonnegative total identifies with the restriction of its integer total
along `n ↦ b + n`. Both support hypotheses are on the original grid. -/
def boundedTotalRestrictionIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) :
    ((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ) ≅
      (K.total (ComplexShape.down ℤ)).restriction
        (ComplexShape.embeddingDownNatToIntShift b) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => boundedTotalXIso K b n hBelow hNeg)
    (fun i j hij => boundedTotalXMap_comm K b i j hBelow hNeg hij)

/-- Actual termwise bounds give the same lower bound on the original native total. -/
theorem totalDegree_isZero_of_bicomplex_bounds
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b n : ℤ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) (hn : n < b) :
    IsZero ((K.total (ComplexShape.down ℤ)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  by_cases hp : p < b
  · exact (hBelow p q hp).eq_of_src _ _
  · exact (hNeg p q (by omega)).eq_of_src _ _

/-- Zero extension of the actual signed restricted total reconstructs the
original integer total under its actual two termwise bounds. -/
def boundedTotalIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) :
    (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).extend
        (ComplexShape.embeddingDownNatToIntShift b) ≅ K.total (ComplexShape.down ℤ) :=
  ((ComplexShape.embeddingDownNatToIntShift b).extendFunctor C).mapIso
      (boundedTotalRestrictionIso K b hBelow hNeg) ≪≫
    HomologicalComplex.restrictExtendDownNatToIntShiftIso
      (K.total (ComplexShape.down ℤ)) b
        (fun n hn => totalDegree_isZero_of_bicomplex_bounds K b n hBelow hNeg hn)

/-- The actual total-degree coordinate maps are natural in bicomplex morphisms. -/
theorem boundedTotalXMap_naturality
    {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L) (b : ℤ) (n : ℕ)
    [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)] :
    boundedTotalXMap K b n ≫
        (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)).f (b + n) =
      (HomologicalComplex₂.total.map ((boundedSignedBicomplexFunctor b).map φ)
        (ComplexShape.down ℕ)).f n ≫ boundedTotalXMap L b n := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  rw [← Category.assoc, ι_boundedTotalXMap_coordinate, Category.assoc,
    HomologicalComplex₂.ιTotal_map]
  rw [HomologicalComplex₂.ιTotal_map_assoc, ι_boundedTotalXMap_coordinate]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ L.ιTotal (ComplexShape.down ℤ)
      (b + p) q (b + n) (by
        change (b + (p : ℤ)) + (q : ℤ) = b + n
        omega)) (boundedSignedCellIso_naturality φ b p q).symm

theorem boundedTotalRestrictionIso_hom_f
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (b : ℤ) [K.HasTotal (ComplexShape.down ℤ)]
    (hBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q)) (n : ℕ) :
    (boundedTotalRestrictionIso K b hBelow hNeg).hom.f n =
      boundedTotalXMap K b n := by
  have h : HomologicalComplex.Hom.isoApp
      (boundedTotalRestrictionIso K b hBelow hNeg) n =
        boundedTotalXIso K b n hBelow hNeg := by
    unfold boundedTotalRestrictionIso
    exact HomologicalComplex.Hom.isoOfComponents_app _ _ n
  have hh := congrArg
    (fun e :
      (((boundedSignedBicomplexFunctor b).obj K).total (ComplexShape.down ℕ)).X n ≅
        (K.total (ComplexShape.down ℤ)).X (b + n) => e.hom) h
  change (boundedTotalRestrictionIso K b hBelow hNeg).hom.f n =
    boundedTotalXMap K b n at hh
  exact hh

/-- If both original grids `K` and `L` vanish for `p < b` or `q < 0`, the signed
restriction comparison square commutes with their actual bicomplex morphism,
using its original induced map on each integer total degree. -/
theorem boundedTotalRestrictionIso_hom_naturality
    {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L) (b : ℤ)
    [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]
    (hKBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hKNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))
    (hLBelow : ∀ p q : ℤ, p < b → IsZero ((L.X p).X q))
    (hLNeg : ∀ p q : ℤ, q < 0 → IsZero ((L.X p).X q)) :
    HomologicalComplex₂.total.map ((boundedSignedBicomplexFunctor b).map φ)
        (ComplexShape.down ℕ) ≫ (boundedTotalRestrictionIso L b hLBelow hLNeg).hom =
      (boundedTotalRestrictionIso K b hKBelow hKNeg).hom ≫
        HomologicalComplex.restrictionMap
          (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ))
          (ComplexShape.embeddingDownNatToIntShift b) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    boundedTotalRestrictionIso_hom_f, boundedTotalRestrictionIso_hom_f]
  change (HomologicalComplex₂.total.map ((boundedSignedBicomplexFunctor b).map φ)
      (ComplexShape.down ℕ)).f n ≫ boundedTotalXMap L b n =
    boundedTotalXMap K b n ≫
      (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)).f (b + n)
  exact (boundedTotalXMap_naturality φ b n).symm

/-- If both original grids `K` and `L` vanish for `p < b` or `q < 0`, the total
comparison square commutes with their actual bicomplex morphism through zero
extension, the signed total map and the supported reconstruction isomorphism. -/
theorem boundedTotalIso_hom_naturality
    {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L) (b : ℤ)
    [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]
    (hKBelow : ∀ p q : ℤ, p < b → IsZero ((K.X p).X q))
    (hKNeg : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))
    (hLBelow : ∀ p q : ℤ, p < b → IsZero ((L.X p).X q))
    (hLNeg : ∀ p q : ℤ, q < 0 → IsZero ((L.X p).X q)) :
    HomologicalComplex.extendMap
        (HomologicalComplex₂.total.map ((boundedSignedBicomplexFunctor b).map φ)
          (ComplexShape.down ℕ)) (ComplexShape.embeddingDownNatToIntShift b) ≫
        (boundedTotalIso L b hLBelow hLNeg).hom =
      (boundedTotalIso K b hKBelow hKNeg).hom ≫
        HomologicalComplex₂.total.map φ (ComplexShape.down ℤ) := by
  let e := ComplexShape.embeddingDownNatToIntShift b
  let f := HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)
  let g := HomologicalComplex₂.total.map ((boundedSignedBicomplexFunctor b).map φ)
    (ComplexShape.down ℕ)
  let hK := fun n hn => totalDegree_isZero_of_bicomplex_bounds K b n hKBelow hKNeg hn
  let hL := fun n hn => totalDegree_isZero_of_bicomplex_bounds L b n hLBelow hLNeg hn
  change HomologicalComplex.extendMap g e ≫
      (HomologicalComplex.extendMap (boundedTotalRestrictionIso L b hLBelow hLNeg).hom e ≫
        (HomologicalComplex.restrictExtendDownNatToIntShiftIso
          (L.total (ComplexShape.down ℤ)) b hL).hom) =
    (HomologicalComplex.extendMap (boundedTotalRestrictionIso K b hKBelow hKNeg).hom e ≫
      (HomologicalComplex.restrictExtendDownNatToIntShiftIso
        (K.total (ComplexShape.down ℤ)) b hK).hom) ≫ f
  rw [← Category.assoc, ← HomologicalComplex.extendMap_comp,
    boundedTotalRestrictionIso_hom_naturality φ b hKBelow hKNeg hLBelow hLNeg,
    HomologicalComplex.extendMap_comp, Category.assoc]
  change HomologicalComplex.extendMap (boundedTotalRestrictionIso K b hKBelow hKNeg).hom e ≫
      (HomologicalComplex.stupidTruncMap f e ≫
        (HomologicalComplex.restrictExtendDownNatToIntShiftIso
          (L.total (ComplexShape.down ℤ)) b hL).hom) = _
  rw [HomologicalComplex.restrictExtendDownNatToIntShiftIso_hom_naturality f b hK hL,
    ← Category.assoc]

/-- The canonical target inherits an actual original term bound at every resolution degree. -/
theorem resolutionZeroTarget_cell_isZero_below_bound (A : ChainComplex C ℤ) (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (p q : ℤ) (hp : p < b) :
    IsZero (((resolutionZeroTarget A).X p).X q) := by
  by_cases hq : q = 0
  · subst q
    exact IsZero.of_iso (hA p hp) (resolutionZeroCellIso A p)
  · exact resolutionZeroTarget_cell_isZero A p q hq

/-- The actual CE bicomplex augmentation induces a quasi-isomorphism of the
original integer totals under the original complex's actual termwise lower bound. -/
theorem quasiIso_totalMap_augmentationBicomplexMap
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    QuasiIso (HomologicalComplex₂.total.map Q.augmentationBicomplexMap
      (ComplexShape.down ℤ)) := by
  let hKBelow : ∀ p q : ℤ, p < b → IsZero ((Q.bicomplex.X p).X q) :=
    fun p q hp => Q.col_zero p (hA p hp) q
  let hKNeg := Q.vanishes
  let hLBelow := resolutionZeroTarget_cell_isZero_below_bound A b hA
  let hLNeg : ∀ p q : ℤ, q < 0 → IsZero (((resolutionZeroTarget A).X p).X q) :=
    fun p q hq => resolutionZeroTarget_cell_isZero A p q (by omega : q ≠ 0)
  let _ : QuasiIso
      (HomologicalComplex₂.total.map (Q.boundedSignedAugmentationMap b)
        (ComplexShape.down ℕ)) := Q.quasiIso_totalMap_boundedSignedAugmentation b
  let f := HomologicalComplex.extendMap
      (HomologicalComplex₂.total.map (Q.boundedSignedAugmentationMap b)
        (ComplexShape.down ℕ)) (ComplexShape.embeddingDownNatToIntShift b)
  let _ : QuasiIso f := by
    change QuasiIso (HomologicalComplex.extendMap
      (HomologicalComplex₂.total.map (Q.boundedSignedAugmentationMap b)
        (ComplexShape.down ℕ)) (ComplexShape.embeddingDownNatToIntShift b))
    infer_instance
  have h : QuasiIso
      ((boundedTotalIso Q.bicomplex b hKBelow hKNeg).hom ≫
        HomologicalComplex₂.total.map Q.augmentationBicomplexMap (ComplexShape.down ℤ)) := by
    rw [← boundedTotalIso_hom_naturality
      Q.augmentationBicomplexMap b hKBelow hKNeg hLBelow hLNeg]
    change QuasiIso (f ≫ (boundedTotalIso (resolutionZeroTarget A) b hLBelow hLNeg).hom)
    let _ : QuasiIso (boundedTotalIso (resolutionZeroTarget A) b hLBelow hLNeg).hom :=
      quasiIso_of_isIso _
    infer_instance
  let _ : QuasiIso
      ((boundedTotalIso Q.bicomplex b hKBelow hKNeg).hom ≫
        HomologicalComplex₂.total.map Q.augmentationBicomplexMap (ComplexShape.down ℤ)) := h
  exact quasiIso_of_comp_left (boundedTotalIso Q.bicomplex b hKBelow hKNeg).hom
    (HomologicalComplex₂.total.map Q.augmentationBicomplexMap (ComplexShape.down ℤ))

/-- The target-total map to `A` uses the native singleton identification on the
summand `(n,0)` in total degree `n`, and is zero on every other summand. -/
def resolutionZeroTotalAugmentation (A : ChainComplex C ℤ)
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] :
    (resolutionZeroTarget A).total (ComplexShape.down ℤ) ⟶ A :=
  (resolutionZeroTarget A).totalAugmentationDownInt A
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 A).hom
    (by
      intro p
      exact CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget_vertical_zero A p)

private def resolutionZeroTotalInverse (A : ChainComplex C ℤ)
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    A.X n ⟶ ((resolutionZeroTarget A).total (ComplexShape.down ℤ)).X n :=
  (resolutionZeroCellIso A n).inv ≫
    (resolutionZeroTarget A).ιTotal (ComplexShape.down ℤ) n 0 n
      (by change n + 0 = n; exact add_zero n)

private theorem resolutionZeroTotalInverse_comp_augmentation (A : ChainComplex C ℤ)
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    resolutionZeroTotalInverse A n ≫ (resolutionZeroTotalAugmentation A).f n =
      𝟙 (A.X n) := by
  unfold resolutionZeroTotalInverse
  rw [Category.assoc]
  change (resolutionZeroCellIso A n).inv ≫
      ((resolutionZeroTarget A).ιTotal (ComplexShape.down ℤ) n 0 n _ ≫
        (resolutionZeroTarget A).totalAugmentationComponentDownInt
          A (resolutionZeroRowIso A).hom n) = 𝟙 (A.X n)
  rw [(resolutionZeroTarget A).ι_totalAugmentationComponentDownInt_zero]
  change (resolutionZeroCellIso A n).inv ≫ (resolutionZeroCellIso A n).hom = 𝟙 _
  exact (resolutionZeroCellIso A n).inv_hom_id

private theorem resolutionZeroTotalAugmentation_comp_inverse (A : ChainComplex C ℤ)
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    (resolutionZeroTotalAugmentation A).f n ≫ resolutionZeroTotalInverse A n =
      𝟙 (((resolutionZeroTarget A).total (ComplexShape.down ℤ)).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by change p + 0 = n at hpq; omega
    subst p
    change (resolutionZeroTarget A).ιTotal (ComplexShape.down ℤ) n 0 n _ ≫
        ((resolutionZeroTarget A).totalAugmentationComponentDownInt
          A (resolutionZeroRowIso A).hom n ≫ resolutionZeroTotalInverse A n) =
      (resolutionZeroTarget A).ιTotal (ComplexShape.down ℤ) n 0 n _ ≫ 𝟙 _
    rw [← Category.assoc,
      (resolutionZeroTarget A).ι_totalAugmentationComponentDownInt_zero]
    unfold resolutionZeroTotalInverse
    change (resolutionZeroCellIso A n).hom ≫
        (resolutionZeroCellIso A n).inv ≫
          (resolutionZeroTarget A).ιTotal (ComplexShape.down ℤ) n 0 n _ = _
    rw [Iso.hom_inv_id_assoc, Category.comp_id]
  · exact (resolutionZeroTarget_cell_isZero A p q hq).eq_of_src _ _

/-- The native total of the target concentrated in resolution degree zero
is canonically isomorphic to the original complex. -/
theorem isIso_resolutionZeroTotalAugmentation (A : ChainComplex C ℤ)
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] :
    IsIso (resolutionZeroTotalAugmentation A) := by
  let _ : ∀ n : ℤ, IsIso ((resolutionZeroTotalAugmentation A).f n) := fun n =>
    ⟨⟨resolutionZeroTotalInverse A n,
      resolutionZeroTotalAugmentation_comp_inverse A n,
      resolutionZeroTotalInverse_comp_augmentation A n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The native total map of the actual CE bicomplex augmentation becomes
the original stored total augmentation through the canonical target comparison. -/
theorem totalMap_augmentationBicomplexMap
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] :
    HomologicalComplex₂.total.map Q.augmentationBicomplexMap (ComplexShape.down ℤ) ≫
        resolutionZeroTotalAugmentation A = Q.totalAugmentation := by
  have h : colZeroMap Q.augmentationBicomplexMap ≫ (resolutionZeroRowIso A).hom =
      Q.aug ≫ 𝟙 A := by
    simpa only [resolutionZeroRowIso, Category.comp_id] using
      Q.augmentationBicomplexMap_colZero
  simpa only [CartanEilenbergResolutionInt.totalAugmentation,
    resolutionZeroTotalAugmentation, resolutionZeroRowIso, Category.comp_id] using
      HomologicalComplex₂.totalAugmentationDownInt_naturality Q.aug
        (resolutionZeroRowIso A).hom Q.aug_vertical_zero
        (resolutionZeroTarget_vertical_zero A) Q.augmentationBicomplexMap (𝟙 A) h

/-- The original stored CE total augmentation is a quasi-isomorphism under
the original termwise bound, earned from the original boundary/homology resolutions. -/
theorem quasiIso_totalAugmentation_of_termwise_bound
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : QuasiIso Q.totalAugmentation := by
  rw [← Q.totalMap_augmentationBicomplexMap]
  let _ : QuasiIso (HomologicalComplex₂.total.map Q.augmentationBicomplexMap
    (ComplexShape.down ℤ)) := Q.quasiIso_totalMap_augmentationBicomplexMap b hA
  let _ : IsIso (resolutionZeroTotalAugmentation A) :=
    isIso_resolutionZeroTotalAugmentation A
  let _ : QuasiIso (resolutionZeroTotalAugmentation A) := quasiIso_of_isIso _
  exact quasiIso_comp
    (HomologicalComplex₂.total.map Q.augmentationBicomplexMap (ComplexShape.down ℤ))
    (resolutionZeroTotalAugmentation A)

/-- A finite containing set of diagonal coordinates: the pairs `(n-q,q)` with
`0 ≤ q ≤ max (n-b) 0`, including both endpoints. The actual nonzero CE cells on
the diagonal belong to this set under the original bound. For `n < b`, its
value is the singleton `{(n,0)}` while every CE cell on that diagonal vanishes. -/
def diagonalSupport (b n : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range ((n - b).toNat + 1)).image
    (fun q : ℕ => (n - (q : ℤ), (q : ℤ)))

private theorem cell_isZero_of_original_bound (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (p q : ℤ) (hp : p < b) :
    IsZero ((Q.bicomplex.X p).X q) :=
  Q.col_zero p (hA p hp) q

/-- Below the original lower bound an entire total diagonal is zero. -/
theorem cell_isZero_of_total_degree_lt (b n : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (hn : n < b)
    (p q : ℤ) (hpq : p + q = n) : IsZero ((Q.bicomplex.X p).X q) := by
  by_cases hp : p < b
  · exact Q.cell_isZero_of_original_bound b hA p q hp
  · exact Q.vanishes p q (by omega)

/-- The actual native total has the original lower bound: every summand
in a total degree below that bound is zero. -/
theorem totalDegree_isZero_of_original_bound
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (b n : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (hn : n < b) :
    IsZero ((Q.bicomplex.total (ComplexShape.down ℤ)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  exact (Q.cell_isZero_of_total_degree_lt b n hA hn p q hpq).eq_of_src _ _

/-- Every nonzero entry on a fixed total diagonal belongs to the
explicit finite containing set determined by the original bound. -/
theorem cell_mem_diagonalSupport (b n : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (p q : ℤ) (hpq : p + q = n)
    (hcell : ¬ IsZero ((Q.bicomplex.X p).X q)) : (p, q) ∈ diagonalSupport b n := by
  have hp : b ≤ p := by
    by_contra h
    exact hcell (Q.cell_isZero_of_original_bound b hA p q (by omega))
  have hq : 0 ≤ q := by
    by_contra h
    exact hcell (Q.vanishes p q (by omega))
  have hcast : (q.toNat : ℤ) = q := by omega
  have hmem : q.toNat < (n - b).toNat + 1 := by omega
  apply Finset.mem_image.mpr
  refine ⟨q.toNat, Finset.mem_range.mpr hmem, ?_⟩
  rw [hcast]
  apply Prod.ext
  · dsimp
    omega
  · rfl

end CategoryTheory.CartanEilenbergResolutionInt

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

/-- The original injective CE product-total augmentation is a quasi-isomorphism
under an actual termwise lower bound. The total remains the native opposite-category
total, so its product convention and original integer degrees are retained. -/
theorem quasiIso_productTotalAugmentation_of_termwise_bound
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (ComplexShape.down ℤ)] (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : QuasiIso Q.productTotalAugmentation := by
  change QuasiIso ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (CategoryTheory.CartanEilenbergResolutionInt.totalAugmentation Q).op)
  apply (HomologicalComplex.quasiIso_unopFunctor_map_iff
    (CategoryTheory.CartanEilenbergResolutionInt.totalAugmentation Q)).2
  exact Q.quasiIso_totalAugmentation_of_termwise_bound b (fun p hp => (hA p hp).op)

end CochainComplex.InjectiveCartanEilenbergResolutionInt
