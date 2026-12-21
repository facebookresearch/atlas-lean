/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixTotalCoefficientAction
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientBoundary
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerTransportIso
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# An integer class in a finite-prefix layer and nonflat tensor loss

A native single cochain row is placed at outer degree one. Its first row-layer homology
coordinate is constructed from the cycle lift and the existing homology descent. The
original finite-prefix projection sends an actual prefix cycle to its unit class.

The doubled-class map from the integers is monic. Tensoring it with ZMod2 gives zero,
although the tensor of the target class is nonzero. The actual mapped row layer also has
a nonzero two-torsion class, transported through the two native single-complex comparisons.

\(r\mapsto 2r g\text{ is monic},\qquad
  (\mathbb Z/2\otimes-)(2g)=0,\qquad 1\otimes g\ne0\).

Source: derived here.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePrefixIntegerTensorLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ChainComplex
open scoped TensorProduct

private abbrev C := ModuleCat.{0} ℤ
private abbrev integerModule : C := ModuleCat.of ℤ ℤ
private abbrev singleRowTerm (M : C) : ChainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.down ℤ) 0).obj M
private abbrev unitRow (M : C) : ChainComplex (ChainComplex C ℤ) ℕ :=
  (HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℕ) 1).obj (singleRowTerm M)

local instance (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) :
    K.HasTotal (ComplexShape.down ℤ) :=
  HomologicalComplex₂.hasTotal_of_hasCoproducts (ComplexShape.down ℤ) K

private abbrev H (M : C) : C :=
  ((rowLayerBicomplex (unitRow M) 1).total (ComplexShape.down ℤ)).homology 1

private def singleCyclesIso (M : C) : (singleRowTerm M).cycles 0 ≅ M := by
  let K := singleRowTerm M
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 M
  let t := HomologicalComplex.liftCycles (K := K) (i := (0 : ℤ)) s.inv (-1 : ℤ)
    (by simp) (by simp [K, singleRowTerm])
  have ht : t ≫ K.iCycles 0 = s.inv :=
    HomologicalComplex.liftCycles_i (K := K) (i := (0 : ℤ)) s.inv (-1 : ℤ)
      (by simp) (by simp [K, singleRowTerm])
  refine { hom := K.iCycles 0 ≫ s.hom, inv := t, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_mono (K.iCycles 0)).mp
    change ((K.iCycles 0 ≫ s.hom) ≫ t) ≫ K.iCycles 0 = (𝟙 _) ≫ K.iCycles 0
    rw [Category.assoc (K.iCycles 0 ≫ s.hom) t (K.iCycles 0), ht,
      Category.assoc (K.iCycles 0) s.hom s.inv, s.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · change t ≫ (K.iCycles 0 ≫ s.hom) = 𝟙 _
    rw [← Category.assoc, ht, s.inv_hom_id]

private def cyclesIsoOfComplexIso {K L : ChainComplex C ℤ} (e : K ≅ L) :
    K.cycles 0 ≅ L.cycles 0 where
  hom := HomologicalComplex.cyclesMap e.hom 0
  inv := HomologicalComplex.cyclesMap e.inv 0
  hom_inv_id := by
    rw [← HomologicalComplex.cyclesMap_comp, e.hom_inv_id, HomologicalComplex.cyclesMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.cyclesMap_comp, e.inv_hom_id, HomologicalComplex.cyclesMap_id]

private def rowCyclesIso (M : C) : ((unitRow M).X 1).cycles 0 ≅ M :=
  cyclesIsoOfComplexIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 (singleRowTerm M)) ≪≫
      singleCyclesIso M

private lemma rowCyclesIso_boundary (M : C) :
    RowCycleBoundaryVanishes (unitRow M) 1 0 (rowCyclesIso M).hom := by
  rw [rowCycleBoundaryVanishes_iff_toCycles]
  let K := (unitRow M).X 1
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 (singleRowTerm M)
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 M
  change K.toCycles 1 0 ≫
    (HomologicalComplex.cyclesMap e.hom 0 ≫ ((singleRowTerm M).iCycles 0 ≫ s.hom)) = 0
  rw [← Category.assoc (HomologicalComplex.cyclesMap e.hom 0)
      ((singleRowTerm M).iCycles 0) s.hom, HomologicalComplex.cyclesMap_i]
  simp only [Category.assoc]
  rw [← Category.assoc (K.toCycles 1 0) (K.iCycles 0) (e.hom.f 0 ≫ s.hom),
    HomologicalComplex.toCycles_i, ← Category.assoc (K.d 1 0) (e.hom.f 0) s.hom,
    ← e.hom.comm 1 0]
  simp only [singleRowTerm, HomologicalComplex.single_obj_d, comp_zero, zero_comp]

private abbrev classMap (M : C) : ((unitRow M).X 1).cycles 0 ⟶ H M :=
  rowLayerCycleMap (unitRow M) 1 0 ≫
    ((rowLayerBicomplex (unitRow M) 1).total (ComplexShape.down ℤ)).homologyπ 1

/-- This coordinate is constructed by exact row-layer descent from the native cycle chart. -/
private def homologyCoordinate (M : C) : H M ≅ M := by
  let a := (rowCyclesIso M).hom
  let t := (rowCyclesIso M).inv
  let c := classMap M
  let d := rowLayerDescHomology (unitRow M) 1 0 a (rowCyclesIso_boundary M)
  have hd : c ≫ d = a :=
    rowLayerCycleClass_descHomology (unitRow M) 1 0 a (rowCyclesIso_boundary M)
  refine { hom := d, inv := t ≫ c, hom_inv_id := ?_, inv_hom_id := ?_ }
  · letI : Epi c := rowLayerCycleMap_homologyπ_epi (Q := unitRow M) (k := 1) 0
    apply (cancel_epi c).mp
    change c ≫ (d ≫ (t ≫ c)) = c ≫ 𝟙 _
    rw [← Category.assoc c d (t ≫ c), hd, ← Category.assoc a t c,
      (rowCyclesIso M).hom_inv_id, Category.id_comp, Category.comp_id]
  · change (t ≫ c) ≫ d = 𝟙 _
    rw [Category.assoc, hd, (rowCyclesIso M).inv_hom_id]

private def originalClass : H integerModule := (homologyCoordinate integerModule).inv (1 : ℤ)

private lemma originalClass_projection : originalClass =
    classMap integerModule ((rowCyclesIso integerModule).inv (1 : ℤ)) := rfl

/-- The unit is detected by the constructed coordinate of the actual first row layer. -/
private theorem originalClass_coordinate : (homologyCoordinate integerModule).hom originalClass = 1 :=
  congrArg (fun f => f (1 : ℤ)) (homologyCoordinate integerModule).inv_hom_id

/-- The original first-layer unit class is nonzero over the integers. -/
private theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  have hr := congrArg (homologyCoordinate integerModule).hom h
  rw [originalClass_coordinate, map_zero] at hr
  exact one_ne_zero hr

private def prefixTermIso (M : C) :
    (rowPrefix (unitRow M) 1).X 1 ≅ (unitRow M).X 1 :=
  eqToIso (rowPrefixX_of_eq (unitRow M) 1 1 rfl)

private def projectedRowComponent (M : C) :
    (rowPrefix (unitRow M) 1).X 1 ⟶ (unitRow M).X 1 :=
  (rowPrefixProjection (unitRow M) 0).f 1 ≫ (rowLayerSingleIso (unitRow M) 1).hom.f 1 ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 ((unitRow M).X 1)).hom

private lemma projectedRowComponent_eq (M : C) :
    projectedRowComponent M = (prefixTermIso M).hom := by
  dsimp only [projectedRowComponent, prefixTermIso]
  rw [rowPrefixProjection_f_of_eq (unitRow M) 0 1 rfl, rowLayerSingleIso_hom_f]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    CategoryTheory.eqToIso]
  simp only [Category.assoc, eqToHom_trans] <;> rfl

private def prefixCyclePoint (M : C) : M ⟶ ((rowPrefix (unitRow M) 1).X 1).cycles 0 :=
  (rowCyclesIso M).inv ≫ HomologicalComplex.cyclesMap (prefixTermIso M).inv 0

private def projectedClassPoint (M : C) : M ⟶ H M :=
  prefixCyclePoint M ≫ HomologicalComplex.cyclesMap (projectedRowComponent M) 0 ≫ classMap M

private lemma projectedClassPoint_eq (M : C) :
    projectedClassPoint M = (homologyCoordinate M).inv := by
  rw [projectedClassPoint, prefixCyclePoint, projectedRowComponent_eq]
  change ((rowCyclesIso M).inv ≫ HomologicalComplex.cyclesMap (prefixTermIso M).inv 0) ≫
      HomologicalComplex.cyclesMap (prefixTermIso M).hom 0 ≫ classMap M =
    (rowCyclesIso M).inv ≫ classMap M
  simp only [Category.assoc]
  rw [← Category.assoc (HomologicalComplex.cyclesMap (prefixTermIso M).inv 0)
      (HomologicalComplex.cyclesMap (prefixTermIso M).hom 0) (classMap M),
    ← HomologicalComplex.cyclesMap_comp, (prefixTermIso M).inv_hom_id,
    HomologicalComplex.cyclesMap_id, Category.id_comp]

/-- An actual prefix cycle projects to the same nonzero first-layer unit with readout one. -/
private theorem prefix_projected_unit :
    (homologyCoordinate integerModule).hom (projectedClassPoint integerModule (1 : ℤ)) = 1 ∧
      projectedClassPoint integerModule (1 : ℤ) ≠ 0 := by
  rw [projectedClassPoint_eq]
  exact ⟨originalClass_coordinate, originalClass_ne_zero⟩

private abbrev F₂ : C ⥤ C := MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))
private instance instF₂Additive : F₂.Additive := by infer_instance

private def mappedRowIso (M : C) :
    mapBicomplex F₂ (unitRow M) ≅ unitRow (F₂.obj M) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (F₂.mapHomologicalComplex (ComplexShape.down ℤ)) (ComplexShape.down ℕ) 1).app
      (singleRowTerm M) ≪≫
    (HomologicalComplex.single (ChainComplex C ℤ) (ComplexShape.down ℕ) 1).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.down ℤ) 0).app M)

private def mappedRowTermIso (M : C) :
    (mapBicomplex F₂ (unitRow M)).X 1 ≅ (unitRow (F₂.obj M)).X 1 :=
  (HomologicalComplex.eval (ChainComplex C ℤ) (ComplexShape.down ℕ) 1).mapIso (mappedRowIso M)

private abbrev H₂ (M : C) : C :=
  ((rowLayerBicomplex (mapBicomplex F₂ (unitRow M)) 1).total (ComplexShape.down ℤ)).homology 1

private def mappedHomologyCoordinate (M : C) : H₂ M ≅ F₂.obj M :=
  rowLayerHomologyTransportIso (Q := mapBicomplex F₂ (unitRow M))
    (R := unitRow (F₂.obj M)) (k := 1) (mappedRowTermIso M) 0 ≪≫
      homologyCoordinate (F₂.obj M)

private def mappedCyclePoint (M : C) :
    F₂.obj M ⟶ ((mapBicomplex F₂ (unitRow M)).X 1).cycles 0 :=
  (rowCyclesIso (F₂.obj M)).inv ≫ HomologicalComplex.cyclesMap (mappedRowTermIso M).inv 0

private abbrev mappedClassMap (M : C) :
    ((mapBicomplex F₂ (unitRow M)).X 1).cycles 0 ⟶ H₂ M :=
  rowLayerCycleMap (mapBicomplex F₂ (unitRow M)) 1 0 ≫
    ((rowLayerBicomplex (mapBicomplex F₂ (unitRow M)) 1).total
      (ComplexShape.down ℤ)).homologyπ 1

private def mappedClassPoint (M : C) : F₂.obj M ⟶ H₂ M :=
  mappedCyclePoint M ≫ mappedClassMap M

private lemma mappedClassPoint_eq (M : C) :
    mappedClassPoint M = (mappedHomologyCoordinate M).inv := by
  let Q := unitRow (F₂.obj M)
  let R := mapBicomplex F₂ (unitRow M)
  let t := (rowCyclesIso (F₂.obj M)).inv
  let cQ := classMap (F₂.obj M)
  let cR := mappedClassMap M
  have hn : cQ ≫ rowLayerHomologyTransport (Q := Q) (R := R) (k := 1)
      (mappedRowTermIso M).inv 0 =
    HomologicalComplex.cyclesMap (mappedRowTermIso M).inv 0 ≫ cR :=
    rowLayerCycleClass_naturality (Q := Q) (R := R) (k := 1) (mappedRowTermIso M).inv 0
  change (t ≫ HomologicalComplex.cyclesMap (mappedRowTermIso M).inv 0) ≫ cR =
    (t ≫ cQ) ≫ rowLayerHomologyTransport (Q := Q) (R := R) (k := 1)
      (mappedRowTermIso M).inv 0
  simpa only [Category.assoc] using (congrArg (fun f => t ≫ f) hn).symm

private def tensorUnit : F₂.obj integerModule := by
  change ZMod 2 ⊗[ℤ] ℤ
  exact (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)

private lemma tensorUnit_ne_zero : tensorUnit ≠ 0 := by
  intro h
  have hr := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  norm_num [tensorUnit, TensorProduct.rid_tmul] at hr

private def mappedClass : H₂ integerModule := mappedClassPoint integerModule tensorUnit

/-- The mapped class starts from an actual mapped-row cycle, and its coordinate is the unit tensor. -/
private theorem mappedClass_coordinate :
    (mappedHomologyCoordinate integerModule).hom mappedClass = tensorUnit := by
  rw [mappedClass, mappedClassPoint_eq]
  exact congrArg (fun f => f tensorUnit) (mappedHomologyCoordinate integerModule).inv_hom_id

/-- The actual tensor-coefficient row layer has a nonzero class. -/
private theorem mappedClass_ne_zero : mappedClass ≠ 0 := by
  intro h
  have hr := congrArg (mappedHomologyCoordinate integerModule).hom h
  rw [mappedClass_coordinate, map_zero] at hr
  exact tensorUnit_ne_zero hr

/-- The detected class in the actual mapped row layer is killed by two. -/
private theorem mappedClass_two : (2 : ℤ) • mappedClass = 0 := by
  have hi := (ModuleCat.mono_iff_injective (mappedHomologyCoordinate integerModule).hom).mp
    (by infer_instance)
  apply hi
  rw [map_zsmul, mappedClass_coordinate, map_zero]
  change (2 : ℤ) • ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0
  rw [TensorProduct.smul_tmul']
  norm_num [zsmul_eq_mul]

private def doubleClassLinear : ℤ →ₗ[ℤ] H integerModule :=
  (LinearMap.toSpanSingleton ℤ (H integerModule) originalClass).comp
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def doubleClassMap : integerModule ⟶ H integerModule := ModuleCat.ofHom doubleClassLinear

private lemma doubleClass_readout (r : ℤ) :
    (homologyCoordinate integerModule).hom (doubleClassMap r) = 2 * r := by
  change (homologyCoordinate integerModule).hom ((2 * r) • originalClass) = 2 * r
  rw [map_smul, originalClass_coordinate, smul_eq_mul, mul_one]

/-- The doubled-class map into the actual integer first-layer homology is monic. -/
private theorem doubleClass_mono : Mono doubleClassMap := by
  apply (ModuleCat.mono_iff_injective doubleClassMap).mpr
  intro r s h
  have hr := congrArg (homologyCoordinate integerModule).hom h
  rw [doubleClass_readout, doubleClass_readout] at hr
  omega

/-- The tensor of the actual target class is nonzero by its original homology readout. -/
private theorem tensor_originalClass_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] originalClass) ≠ 0 := by
  intro h
  let read := (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
      (homologyCoordinate integerModule).hom.hom)
  have hr := congrArg read h
  norm_num [read, LinearMap.comp_apply, TensorProduct.map_tmul,
    originalClass_coordinate, TensorProduct.rid_tmul] at hr

/-- Tensoring the proved doubled-class embedding with ZMod2 gives the zero map. -/
private theorem tensor_doubleClass_zero : F₂.map doubleClassMap = 0 := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul a r =>
    change (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) doubleClassLinear)
      (a ⊗ₜ[ℤ] r) = 0
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change a ⊗ₜ[ℤ] ((2 * r) • originalClass) = 0
    rw [TensorProduct.tmul_smul, show (2 : ℤ) * r = r * 2 by omega, mul_smul,
      TensorProduct.smul_tmul']
    norm_num [zsmul_eq_mul]
  | add x y hx hy => rw [map_add, hx, hy, zero_add]

/-- The nonzero source tensor prevents the zero coefficient image from being monic. -/
private theorem tensor_doubleClass_not_mono : ¬Mono (F₂.map doubleClassMap) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (F₂.map doubleClassMap)).mp h
  apply tensorUnit_ne_zero
  apply hi
  rw [tensor_doubleClass_zero]
  rfl

example :
    (homologyCoordinate integerModule).hom (projectedClassPoint integerModule (1 : ℤ)) = 1 ∧
      projectedClassPoint integerModule (1 : ℤ) ≠ 0 := prefix_projected_unit

example : originalClass ≠ 0 ∧ mappedClass ≠ 0 ∧ (2 : ℤ) • mappedClass = 0 ∧
    Mono doubleClassMap ∧ F₂.map doubleClassMap = 0 ∧ ¬Mono (F₂.map doubleClassMap) ∧
      ((1 : ZMod 2) ⊗ₜ[ℤ] originalClass) ≠ 0 :=
  ⟨originalClass_ne_zero, mappedClass_ne_zero, mappedClass_two, doubleClass_mono,
    tensor_doubleClass_zero, tensor_doubleClass_not_mono, tensor_originalClass_ne_zero⟩


namespace ReusableFunctorChecks

private abbrev integerRow : ChainComplex C ℕ :=
  (HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj integerModule

private def integerScalar (r : ℤ) : integerModule ⟶ integerModule :=
  ModuleCat.ofHom
    { toFun := fun x => r * x
      map_add' := fun x y => mul_add r x y
      map_smul' := by
        intro a x
        change r * (a * x) = a * (r * x)
        exact mul_left_comm r a x }

private def scalarRow (r : ℤ) : integerRow ⟶ integerRow :=
  (HomologicalComplex.single C (ComplexShape.down ℕ) 1).map (integerScalar r)

private abbrev termChart : integerRow.X 1 ≅ integerModule :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 integerModule

private def prefixChart : (rowPrefix integerRow 1).X 1 ≅ integerModule :=
  eqToIso (rowPrefixX_of_eq integerRow 1 1 rfl) ≪≫ termChart

private lemma prefixChart_hom :
    prefixChart.hom = (rowPrefixι integerRow 1).f 1 ≫ termChart.hom := by
  rw [rowPrefixι_f_of_le integerRow 1 1 (le_refl 1)]
  rfl

private lemma scalarRow_term (r : ℤ) :
    (scalarRow r).f 1 ≫ termChart.hom = termChart.hom ≫ integerScalar r := by
  rw [scalarRow, HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A retained scalar map has its original integer coordinate under the prefix functor. -/
private lemma prefix_scalar_coordinate (r : ℤ) :
    prefixChart.inv ≫ ((rowPrefixFunctor C 1).map (scalarRow r)).f 1 ≫
      prefixChart.hom = integerScalar r := by
  have h := congrArg (fun f => f.f 1) (rowPrefixFunctor_map_iota C 1 (scalarRow r))
  simp only [HomologicalComplex.comp_f] at h
  calc
    prefixChart.inv ≫ ((rowPrefixFunctor C 1).map (scalarRow r)).f 1 ≫
        prefixChart.hom =
      prefixChart.inv ≫
        (((rowPrefixFunctor C 1).map (scalarRow r)).f 1 ≫
          (rowPrefixι integerRow 1).f 1) ≫ termChart.hom := by
      rw [prefixChart_hom]
      simp only [Category.assoc]
    _ = prefixChart.inv ≫
        ((rowPrefixι integerRow 1).f 1 ≫ (scalarRow r).f 1) ≫ termChart.hom := by
      rw [h]
    _ = prefixChart.inv ≫
        ((rowPrefixι integerRow 1).f 1 ≫ termChart.hom) ≫ integerScalar r := by
      simp only [Category.assoc, scalarRow_term]
    _ = integerScalar r := by
      rw [← prefixChart_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]

private lemma prefix_scalar_value (r x : ℤ) :
    prefixChart.hom
      (((rowPrefixFunctor C 1).map (scalarRow r)).f 1 (prefixChart.inv x)) = r * x := by
  have h := congrArg (fun f => f x) (prefix_scalar_coordinate r)
  exact h

/-- The retained multiplication-by-two map is nonzero on the original integer coordinate. -/
example :
    prefixChart.hom
      (((rowPrefixFunctor C 1).map (scalarRow 2)).f 1 (prefixChart.inv 1)) = 2 ∧
      ((rowPrefixFunctor C 1).map (scalarRow 2)).f 1 ≠ 0 := by
  constructor
  · simpa only [mul_one] using prefix_scalar_value 2 1
  · intro h
    have hv := prefix_scalar_value 2 1
    rw [h] at hv
    change prefixChart.hom 0 = 2 * 1 at hv
    rw [map_zero] at hv
    norm_num at hv

/-- Composition of the retained scalar maps reads as the integer product six. -/
example :
    prefixChart.inv ≫
      ((rowPrefixFunctor C 1).map (scalarRow 2 ≫ scalarRow 3)).f 1 ≫
        prefixChart.hom = integerScalar 6 := by
  rw [Functor.map_comp, HomologicalComplex.comp_f]
  have hc :
      prefixChart.inv ≫
        (((rowPrefixFunctor C 1).map (scalarRow 2)).f 1 ≫
          ((rowPrefixFunctor C 1).map (scalarRow 3)).f 1) ≫ prefixChart.hom =
      (prefixChart.inv ≫ ((rowPrefixFunctor C 1).map (scalarRow 2)).f 1 ≫
        prefixChart.hom) ≫
      (prefixChart.inv ≫ ((rowPrefixFunctor C 1).map (scalarRow 3)).f 1 ≫
        prefixChart.hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hc, prefix_scalar_coordinate, prefix_scalar_coordinate]
  ext x
  change 3 * (2 * x) = 6 * x
  ring

/-- The zero cut kills the degree-one term of the same nonzero scalar map. -/
example : ((rowPrefixFunctor C 0).map (scalarRow 2)).f 1 = 0 := by
  have hz : IsZero ((rowPrefix integerRow 0).X 1) := by
    change IsZero (rowPrefixX integerRow 0 1)
    rw [rowPrefixX_of_not_le integerRow 0 1 (by decide)]
    exact isZero_zero C
  exact hz.eq_of_src _ _

/-- The reusable adjacent-step transformation uses the provider's original inclusion law. -/
example :
    (rowPrefixFunctorStep C 1).app integerRow ≫
      (rowPrefixFunctorι C 2).app integerRow = (rowPrefixFunctorι C 1).app integerRow :=
  rowPrefixStep_comp_ι integerRow 1

/-- The projection transformation retains its square for the nonzero scalar chain map. -/
example :
    (rowPrefixFunctor C 1).map (scalarRow 2) ≫
      (rowPrefixFunctorProjection C 0).app integerRow =
    (rowPrefixFunctorProjection C 0).app integerRow ≫
      (rowLayerFunctor C 1).map (scalarRow 2) :=
  (rowPrefixFunctorProjection C 0).naturality (scalarRow 2)

/-- The native comparison transformation commutes with the original scalar chain map. -/
example :
    (rowPrefixFunctor C 1).map (scalarRow 2) ≫
      (rowPrefixFunctorNativeIso C 1).hom.app integerRow =
    (rowPrefixFunctorNativeIso C 1).hom.app integerRow ≫
      ((ComplexShape.embeddingDownNatInitialSegment 1).stupidTruncFunctor C).map
        (scalarRow 2) :=
  (rowPrefixFunctorNativeIso C 1).hom.naturality (scalarRow 2)

end ReusableFunctorChecks

end MathlibExtTest.FinitePrefixIntegerTensorLoss
