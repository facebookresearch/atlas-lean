/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainShortExact
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Homology of countable products of sequential cochain complexes

Exact countable products commute with the native homology of integer
cochain complexes. The comparison is obtained by applying the exact
discrete-limit functor to the original cochain diagram. Native pointwise
limits compare that product with the chosen product of complexes.

Every product projection is retained. Consequently the original cochain
Roos difference becomes the identity-minus-shift difference of the actual
homology tower. No homology comparison or vanishing is an input hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C]

/-- The original tower objects, regarded as a discrete diagram of complexes. -/
abbrev sequentialCochainDiscreteDiagram (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    Discrete ℕ ⥤ CochainComplex C ℤ :=
  Discrete.functor (fun n : ℕ => T.obj (op n))

/-- The original cochain diagram in the category of discrete diagrams.
Its differentials are the original differentials at every tower object. -/
def sequentialCochainDiagramComplex (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    CochainComplex (Discrete ℕ ⥤ C) ℤ where
  X i := sequentialCochainDiscreteDiagram T ⋙
    HomologicalComplex.eval C (ComplexShape.up ℤ) i
  d i j := { app n := (T.obj (op n.as)).d i j }
  shape i j h := by
    ext n
    exact (T.obj (op n.as)).shape i j h
  d_comp_d' i j k _ _ := by
    ext n
    exact (T.obj (op n.as)).d_comp_d i j k

/-- The native pointwise product cone of the original complexes. -/
abbrev sequentialCochainPointwiseProductCone (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :=
  HomologicalComplex.coneOfHasLimitEval (sequentialCochainDiscreteDiagram T)

/-- The pointwise product is the native limit point of this cone. -/
abbrev sequentialCochainPointwiseProduct (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    CochainComplex C ℤ :=
  (sequentialCochainPointwiseProductCone T).pt

/-- Native pointwise limits prove that the original product cone is limiting. -/
def sequentialCochainPointwiseProductIsLimit (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    IsLimit (sequentialCochainPointwiseProductCone T) :=
  HomologicalComplex.isLimitConeOfHasLimitEval (sequentialCochainDiscreteDiagram T)

/-- The original nth pointwise product projection. -/
abbrev sequentialCochainPointwiseProjection
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    sequentialCochainPointwiseProduct T ⟶ T.obj (op n) :=
  (sequentialCochainPointwiseProductCone T).π.app (Discrete.mk n)

/-- The native chosen product compares with the actual pointwise product. -/
def sequentialCochainProductPointwiseIso (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialProduct T ≅ sequentialCochainPointwiseProduct T :=
  limit.isoLimitCone
    ⟨sequentialCochainPointwiseProductCone T, sequentialCochainPointwiseProductIsLimit T⟩

/-- The comparison retains each original product-of-complexes projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainProductPointwiseIso_hom_projection
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    (sequentialCochainProductPointwiseIso T).hom ≫
        sequentialCochainPointwiseProjection T n =
      Pi.π (fun n : ℕ => T.obj (op n)) n :=
  limit.isoLimitCone_hom_π
    ⟨sequentialCochainPointwiseProductCone T, sequentialCochainPointwiseProductIsLimit T⟩
    (Discrete.mk n)

/-- A projection of the native discrete-limit functor to an original object. -/
def sequentialDiscreteLimitProjection (n : Discrete ℕ) :
    (lim (J := Discrete ℕ) (C := C)) ⟶ (evaluation (Discrete ℕ) C).obj n where
  app F := limit.π F n
  naturality _ _ f := limMap_π f n

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local instance sequentialDiscreteLimitPreservesHomology :
    (lim (J := Discrete ℕ) (C := C)).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

local instance sequentialDiscreteEvaluationPreservesHomology (n : Discrete ℕ) :
    ((evaluation (Discrete ℕ) C).obj n).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The actual homology tower of the original cochain tower. -/
abbrev sequentialCochainHomologyTower (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    ℕᵒᵖ ⥤ C :=
  T ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i

/-- Evaluation of the original diagram homology gives precisely the
native homology of each original tower object. -/
def sequentialCochainDiagramHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialCochainDiagramComplex T).homology i ≅
      Discrete.functor (fun n : ℕ => (T.obj (op n)).homology i) :=
  Discrete.natIso (fun n =>
    (ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
      ((evaluation (Discrete ℕ) C).obj n)).symm)

/-- The actual component of the diagram-homology comparison is the
inverse of the native evaluation-homology comparison. -/
@[simp]
theorem sequentialCochainDiagramHomologyIso_hom_app
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : Discrete ℕ) :
    (sequentialCochainDiagramHomologyIso T i).hom.app n =
      (ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
        ((evaluation (Discrete ℕ) C).obj n)).inv := rfl

/-- Exact countable products compare the homology of the native
pointwise product with the product of original homology objects. -/
def sequentialCochainPointwiseHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialCochainPointwiseProduct T).homology i ≅
      sequentialProduct (sequentialCochainHomologyTower T i) :=
  ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
      (lim (J := Discrete ℕ) (C := C)) ≪≫
    (lim (J := Discrete ℕ) (C := C)).mapIso (sequentialCochainDiagramHomologyIso T i)

/-- The exact-product homology comparison retains the original nth
projection, as a native homology map. -/
@[reassoc (attr := simp)]
theorem sequentialCochainPointwiseHomologyIso_hom_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (sequentialCochainPointwiseHomologyIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (op n)).homology i) n =
      HomologicalComplex.homologyMap (sequentialCochainPointwiseProjection T n) i := by
  let S := (sequentialCochainDiagramComplex T).sc i
  let L := lim (J := Discrete ℕ) (C := C)
  let E := (evaluation (Discrete ℕ) C).obj (Discrete.mk n)
  let p : L ⟶ E := sequentialDiscreteLimitProjection (C := C) (Discrete.mk n)
  have hProjection :
      (sequentialCochainPointwiseHomologyIso T i).hom ≫
          Pi.π (fun k : ℕ => (T.obj (op k)).homology i) n =
        (S.mapHomologyIso L).hom ≫ p.app S.homology ≫ (S.mapHomologyIso E).inv := by
    let j : Discrete ℕ := Discrete.mk n
    let D := Discrete.functor (fun k : ℕ => (T.obj (op k)).homology i)
    let α : S.homology ⟶ D := (sequentialCochainDiagramHomologyIso T i).hom
    let a : (S.map L).homology ⟶ L.obj S.homology := (S.mapHomologyIso L).hom
    let q : L.obj D ⟶ (S.map E).homology := Pi.π (fun k : ℕ => (T.obj (op k)).homology i) n
    have hIso : (sequentialCochainPointwiseHomologyIso T i).hom = a ≫ L.map α := rfl
    have hLimit : L.map α ≫ q = p.app S.homology ≫ α.app j := limMap_π α j
    have hComponent : α.app j = (S.mapHomologyIso E).inv :=
      sequentialCochainDiagramHomologyIso_hom_app T i j
    have hProjected : L.map α ≫ q = p.app S.homology ≫ (S.mapHomologyIso E).inv :=
      hLimit.trans (congrArg (fun k => p.app S.homology ≫ k) hComponent)
    exact (congrArg (fun k => k ≫ q) hIso).trans
      ((Category.assoc a (L.map α) q).trans (congrArg (fun k => a ≫ k) hProjected))
  have hMap : S.mapNatTrans p =
      (shortComplexFunctor C (ComplexShape.up ℤ) i).map
        (sequentialCochainPointwiseProjection T n) := by
    apply ShortComplex.hom_ext <;> rfl
  have hHomology : ShortComplex.homologyMap (S.mapNatTrans p) =
      HomologicalComplex.homologyMap (sequentialCochainPointwiseProjection T n) i :=
    congrArg (fun f : S.map L ⟶ S.map E => ShortComplex.homologyMap f) hMap
  exact hProjection.trans ((ShortComplex.homologyMap_mapNatTrans S p).symm.trans hHomology)

/-- The native chosen product has the same canonical homology-product
comparison, through the original pointwise limiting cone. -/
def sequentialCochainProductHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialProduct T).homology i ≅
      sequentialProduct (sequentialCochainHomologyTower T i) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).mapIso
      (sequentialCochainProductPointwiseIso T) ≪≫
    sequentialCochainPointwiseHomologyIso T i

/-- The chosen-product comparison retains every original homology projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainProductHomologyIso_hom_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (sequentialCochainProductHomologyIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (op n)).homology i) n =
      HomologicalComplex.homologyMap (Pi.π (fun n : ℕ => T.obj (op n)) n) i := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  let e := (sequentialCochainProductPointwiseIso T).hom
  let h := (sequentialCochainPointwiseHomologyIso T i).hom
  let p := sequentialCochainPointwiseProjection T n
  let q : sequentialProduct (sequentialCochainHomologyTower T i) ⟶ H.obj (T.obj (op n)) :=
    Pi.π (fun k : ℕ => (T.obj (op k)).homology i) n
  have hq : h ≫ q = H.map p := sequentialCochainPointwiseHomologyIso_hom_π T i n
  have hProjection : (H.map e ≫ h) ≫ q = H.map (e ≫ p) :=
    (Category.assoc (H.map e) h q).trans
      ((congrArg (fun k => H.map e ≫ k) hq).trans (H.map_comp e p).symm)
  exact hProjection.trans
    (congrArg (fun k : sequentialProduct T ⟶ T.obj (op n) => H.map k)
      (sequentialCochainProductPointwiseIso_hom_projection T n))

/-- Homology of the original cochain difference is the literal Roos
difference of the actual homology tower. -/
theorem sequentialCochainProductHomologyIso_difference
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    HomologicalComplex.homologyMap (sequentialDifference T) i ≫
        (sequentialCochainProductHomologyIso T i).hom =
      (sequentialCochainProductHomologyIso T i).hom ≫
        sequentialDifference (sequentialCochainHomologyTower T i) := by
  apply Pi.hom_ext
  intro n
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  let π (k : ℕ) : sequentialProduct T ⟶ T.obj (op k) :=
    Pi.π (fun j : ℕ => T.obj (op j)) k
  let ρ (k : ℕ) : sequentialProduct (sequentialCochainHomologyTower T i) ⟶ H.obj (T.obj (op k)) :=
    Pi.π (fun j : ℕ => (sequentialCochainHomologyTower T i).obj (op j)) k
  let e := (sequentialCochainProductHomologyIso T i).hom
  let δ := sequentialDifference T
  let δH := sequentialDifference (sequentialCochainHomologyTower T i)
  let t := T.map (homOfLE (Nat.le_succ n)).op
  have hπ : e ≫ ρ n = H.map (π n) := sequentialCochainProductHomologyIso_hom_π T i n
  have hπNext : e ≫ ρ (n + 1) = H.map (π (n + 1)) :=
    sequentialCochainProductHomologyIso_hom_π T i (n + 1)
  have hδ : δ ≫ π n = π n - π (n + 1) ≫ t := sequentialDifference_π T n
  have hδH : δH ≫ ρ n = ρ n - ρ (n + 1) ≫ H.map t :=
    sequentialDifference_π (sequentialCochainHomologyTower T i) n
  have hLeft : (H.map δ ≫ e) ≫ ρ n = H.map (π n) - H.map (π (n + 1) ≫ t) := by
    calc
      _ = H.map δ ≫ (e ≫ ρ n) := Category.assoc (H.map δ) e (ρ n)
      _ = H.map δ ≫ H.map (π n) := congrArg (fun k => H.map δ ≫ k) hπ
      _ = H.map (δ ≫ π n) := (H.map_comp δ (π n)).symm
      _ = H.map (π n - π (n + 1) ≫ t) :=
        congrArg (fun k : sequentialProduct T ⟶ T.obj (op n) => H.map k) hδ
      _ = _ := H.map_sub
  have hRight : (e ≫ δH) ≫ ρ n = H.map (π n) - H.map (π (n + 1) ≫ t) := by
    calc
      _ = e ≫ (δH ≫ ρ n) := Category.assoc e δH (ρ n)
      _ = e ≫ (ρ n - ρ (n + 1) ≫ H.map t) := congrArg (fun k => e ≫ k) hδH
      _ = (e ≫ ρ n) - (e ≫ (ρ (n + 1) ≫ H.map t)) :=
        Preadditive.comp_sub e (ρ n) (ρ (n + 1) ≫ H.map t)
      _ = (e ≫ ρ n) - ((e ≫ ρ (n + 1)) ≫ H.map t) :=
        congrArg (fun k => (e ≫ ρ n) - k) (Category.assoc e (ρ (n + 1)) (H.map t)).symm
      _ = H.map (π n) - (H.map (π (n + 1)) ≫ H.map t) :=
        congrArg₂ (fun k l : H.obj (sequentialProduct T) ⟶ H.obj (T.obj (op n)) => k - l)
          hπ (congrArg (fun k => k ≫ H.map t) hπNext)
      _ = _ := congrArg (fun k => H.map (π n) - k) (H.map_comp (π (n + 1)) t).symm
  exact hLeft.trans hRight.symm

/-- The original product-homology comparison is natural in arbitrary
maps of the original towers. -/
@[reassoc]
theorem sequentialCochainProductHomologyIso_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) (i : ℤ) :
    HomologicalComplex.homologyMap (sequentialProductMap α) i ≫
        (sequentialCochainProductHomologyIso U i).hom =
      (sequentialCochainProductHomologyIso T i).hom ≫
        sequentialProductMap
          (Functor.whiskerRight α (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)) := by
  apply Pi.hom_ext
  intro n
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  let pT : sequentialProduct T ⟶ T.obj (op n) := Pi.π (fun k : ℕ => T.obj (op k)) n
  let pU : sequentialProduct U ⟶ U.obj (op n) := Pi.π (fun k : ℕ => U.obj (op k)) n
  let qT : sequentialProduct (sequentialCochainHomologyTower T i) ⟶ H.obj (T.obj (op n)) :=
    Pi.π (fun k : ℕ => (sequentialCochainHomologyTower T i).obj (op k)) n
  let qU : sequentialProduct (sequentialCochainHomologyTower U i) ⟶ H.obj (U.obj (op n)) :=
    Pi.π (fun k : ℕ => (sequentialCochainHomologyTower U i).obj (op k)) n
  let eT := (sequentialCochainProductHomologyIso T i).hom
  let eU := (sequentialCochainProductHomologyIso U i).hom
  let f := α.app (op n)
  let m := sequentialProductMap α
  let mH := sequentialProductMap (Functor.whiskerRight α H)
  have hT : eT ≫ qT = H.map pT := sequentialCochainProductHomologyIso_hom_π T i n
  have hU : eU ≫ qU = H.map pU := sequentialCochainProductHomologyIso_hom_π U i n
  have hm : m ≫ pU = pT ≫ f := sequentialProductMap_π α n
  have hmH : mH ≫ qU = qT ≫ H.map f := sequentialProductMap_π (Functor.whiskerRight α H) n
  have hLeft : (H.map m ≫ eU) ≫ qU = H.map (pT ≫ f) := by
    calc
      _ = H.map m ≫ (eU ≫ qU) := Category.assoc (H.map m) eU qU
      _ = H.map m ≫ H.map pU := congrArg (fun k => H.map m ≫ k) hU
      _ = H.map (m ≫ pU) := (H.map_comp m pU).symm
      _ = _ := congrArg (fun k : sequentialProduct T ⟶ U.obj (op n) => H.map k) hm
  have hRight : (eT ≫ mH) ≫ qU = H.map (pT ≫ f) := by
    calc
      _ = eT ≫ (mH ≫ qU) := Category.assoc eT mH qU
      _ = eT ≫ (qT ≫ H.map f) := congrArg (fun k => eT ≫ k) hmH
      _ = (eT ≫ qT) ≫ H.map f := (Category.assoc eT qT (H.map f)).symm
      _ = H.map pT ≫ H.map f := congrArg (fun k => k ≫ H.map f) hT
      _ = _ := (H.map_comp pT f).symm
  exact hLeft.trans hRight.symm

end ExactProducts

end HomologicalComplex
