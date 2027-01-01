/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ConnesSBIIntegerCoefficientLoss
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Nonzero periodicity with coefficient loss

The integer object concentrated in degree zero is a mixed complex with zero B.
Its earned SBI diagram is exact, and all even cyclic objects are identified with
the original integers by iterated S. These nonzero periodicity arrows survive
reduction modulo two, while the nonzero doubled-identity SBI morphism disappears.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ConnesSBIPeriodicCoefficientControls

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.NatSBIDiagram
open ConnesSBIIntegerCoefficientLoss

/-- The original rank-one object supported in degree zero. -/
def singleMixed : MixedComplex C where
  underlying := (single C (ComplexShape.down ℕ) 0).obj integerObject
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by exact zero_comp
  anticomm _ := by simp

/-- The single-object homology comparison is the original degree-zero integer readout. -/
def ordinaryZeroIso : singleMixed.underlying.homology 0 ≅ integerObject :=
  singleObjHomologySelfIso (ComplexShape.down ℕ) 0 integerObject

/-- Every positive ordinary homology object of this original mixed complex vanishes. -/
lemma ordinary_positive_isZero (n : ℕ) (hn : 0 < n) :
    IsZero (singleMixed.underlying.homology n) :=
  isZero_single_obj_homology (ComplexShape.down ℕ) 0 integerObject n (by omega)

/-- The Connes construction earns the original exact SBI diagram. -/
lemma original_exact : singleMixed.connesSBIPresentation.sbiDiagram.Exact :=
  singleMixed.connesSBIPresentation.sbiDiagram_exact

/-- The earned degree-zero inclusion identifies cyclic degree zero with the original integers. -/
def cyclicZeroIso : singleMixed.connesCyclicData.HC 0 ≅ integerObject := by
  letI := singleMixed.connesCyclicData.isIso_I_zero
  exact (asIso (singleMixed.connesCyclicData.I 0)).symm ≪≫ ordinaryZeroIso

/-- The actual periodicity arrows identify every even cyclic object with the original integers. -/
def evenCyclicIso (k : ℕ) : singleMixed.connesCyclicData.HC (evenDegree 0 k) ≅ integerObject :=
  singleMixed.connesPeriodicityHomologyIso 0 k
    (fun r _ => ordinary_positive_isZero _ (by omega))
    (fun r _ => ordinary_positive_isZero _ (by omega)) ≪≫ cyclicZeroIso

/-- The even cyclic readout has the original iterated S followed by the degree-zero readout. -/
lemma evenCyclicIso_hom (k : ℕ) :
    (evenCyclicIso k).hom = singleMixed.connesIteratedS 0 k ≫ cyclicZeroIso.hom := rfl

/-- The recursive even-degree readout states the corresponding isomorphism in degree 2k. -/
def evenCyclicTwoMulIso (k : ℕ) : singleMixed.connesCyclicData.HC (2 * k) ≅ integerObject :=
  (eqToIso (congrArg singleMixed.connesCyclicData.HC
    (by simpa only [Nat.zero_add] using evenDegree_eq 0 k))).symm ≪≫ evenCyclicIso k

/-- Each original even periodicity arrow retains the two adjacent integer readouts. -/
lemma S_even_readout (k : ℕ) :
    singleMixed.connesCyclicData.S (evenDegree 0 k) ≫ (evenCyclicIso k).hom =
      (evenCyclicIso (k + 1)).hom := by
  rw [evenCyclicIso_hom, evenCyclicIso_hom]
  change singleMixed.connesCyclicData.S (evenDegree 0 k) ≫
      (singleMixed.connesIteratedS 0 k ≫ cyclicZeroIso.hom) =
    (singleMixed.connesCyclicData.S (evenDegree 0 k) ≫
      singleMixed.connesIteratedS 0 k) ≫ cyclicZeroIso.hom
  exact (Category.assoc _ _ _).symm

/-- The original periodicity is invertible in every even degree. -/
lemma S_even_isIso (k : ℕ) : IsIso (singleMixed.connesCyclicData.S (evenDegree 0 k)) :=
  singleMixed.connesSBIPresentation.sbiDiagram.isIso_S_of_isZero_H original_exact
    (evenDegree 0 k) (ordinary_positive_isZero _ (by omega))
    (ordinary_positive_isZero _ (by omega))

/-- The original integer identity has nonzero value on one. -/
lemma integer_identity_ne_zero : (𝟙 integerObject : integerObject ⟶ integerObject) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : integerObject ⟶ integerObject => f.hom (1 : ℤ)) h
  change (1 : ℤ) = 0 at hh
  exact one_ne_zero hh

/-- Every original even periodicity arrow is nonzero. -/
lemma S_even_ne_zero (k : ℕ) : singleMixed.connesCyclicData.S (evenDegree 0 k) ≠ 0 := by
  intro h
  have hs := S_even_readout k
  rw [h, zero_comp] at hs
  let X := singleMixed.connesCyclicData.HC (evenDegree 0 (k + 1))
  let e : X ≅ integerObject := evenCyclicIso (k + 1)
  have hHom : e.hom = 0 := hs.symm
  have hComp := congrArg (fun f : X ⟶ integerObject => e.inv ≫ f) hHom
  exact integer_identity_ne_zero
    (e.inv_hom_id.symm.trans (hComp.trans (comp_zero (f := e.inv) (Z := integerObject))))

/-- The coefficient image retains the even cyclic readout of the original integers. -/
def coefficientEvenCyclicIso (k : ℕ) :
    reduction.obj (singleMixed.connesCyclicData.HC (evenDegree 0 k)) ≅
      reduction.obj integerObject := reduction.mapIso (evenCyclicIso k)

/-- Each coefficient even cyclic object remains nonzero. -/
lemma coefficient_even_identity_ne_zero (k : ℕ) :
    (𝟙 (reduction.obj (singleMixed.connesCyclicData.HC (evenDegree 0 k))) :
      reduction.obj (singleMixed.connesCyclicData.HC (evenDegree 0 k)) ⟶
        reduction.obj (singleMixed.connesCyclicData.HC (evenDegree 0 k))) ≠ 0 := by
  intro h
  let e := coefficientEvenCyclicIso k
  have hh := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
  have hz : (𝟙 (reduction.obj integerObject) :
      reduction.obj integerObject ⟶ reduction.obj integerObject) = 0 := by
    simpa only [Category.id_comp, Iso.inv_hom_id, comp_zero, zero_comp] using hh
  exact coefficient_identity_ne_zero hz

/-- The nonzero original periodicity arrows survive the same coefficient functor. -/
lemma coefficient_S_even_ne_zero (k : ℕ) :
    reduction.map (singleMixed.connesCyclicData.S (evenDegree 0 k)) ≠ 0 := by
  intro h
  have hs := congrArg (fun f => reduction.map f) (S_even_readout k)
  rw [reduction.map_comp, h, zero_comp] at hs
  let e := coefficientEvenCyclicIso (k + 1)
  have he : e.hom = 0 := hs.symm
  have hi := congrArg (fun f => e.inv ≫ f) he
  have hz : (𝟙 (reduction.obj integerObject) :
      reduction.obj integerObject ⟶ reduction.obj integerObject) = 0 := by
    simpa only [Iso.inv_hom_id, comp_zero] using hi
  exact coefficient_identity_ne_zero hz

/-- The original doubled identity is a full SBI morphism, with both component families. -/
def doubledDiagram : singleMixed.connesSBIPresentation.sbiDiagram ⟶
    singleMixed.connesSBIPresentation.sbiDiagram := (2 : ℕ) • 𝟙 _

/-- The original cyclic doubled-identity component has the scalar-two integer readout. -/
lemma doubledDiagram_readout (k : ℕ) :
    (evenCyclicIso k).inv ≫ doubledDiagram.hcMap (evenDegree 0 k) ≫
      (evenCyclicIso k).hom = scalarTwo := by
  let X := singleMixed.connesCyclicData.HC (evenDegree 0 k)
  let e : X ≅ integerObject := evenCyclicIso k
  change e.inv ≫ ((2 : ℕ) • 𝟙 X) ≫ e.hom = (2 : ℕ) • 𝟙 integerObject
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, e.inv_hom_id]

/-- The original doubled-identity SBI morphism is nonzero. -/
lemma doubledDiagram_ne_zero : doubledDiagram ≠ 0 := by
  intro h
  let X := singleMixed.connesCyclicData.HC (evenDegree 0 0)
  let e : X ≅ integerObject := evenCyclicIso 0
  have hh := congrArg
    (fun f : singleMixed.connesSBIPresentation.sbiDiagram ⟶
        singleMixed.connesSBIPresentation.sbiDiagram =>
      e.inv ≫ f.hcMap (evenDegree 0 0) ≫ e.hom) h
  change e.inv ≫ doubledDiagram.hcMap (evenDegree 0 0) ≫ e.hom =
    e.inv ≫ (0 : X ⟶ X) ≫ e.hom at hh
  have hZero : e.inv ≫ (0 : X ⟶ X) ≫ e.hom = 0 := by
    rw [zero_comp, comp_zero]
  exact scalarTwo_ne_zero ((doubledDiagram_readout 0).symm.trans (hh.trans hZero))

/-- Coefficients kill every original ordinary and cyclic doubled-identity component. -/
lemma map_doubledDiagram_zero : mapCoefficientHom reduction doubledDiagram = 0 := by
  apply NatSBIDiagram.hom_ext
  · intro n
    let X := singleMixed.connesSBIPresentation.sbiDiagram.H n
    change reduction.map ((2 : ℕ) • 𝟙 X) = 0
    exact reduction_doubleIdentity_zero X
  · intro n
    let X := singleMixed.connesSBIPresentation.sbiDiagram.HC n
    change reduction.map ((2 : ℕ) • 𝟙 X) = 0
    exact reduction_doubleIdentity_zero X

/-- A nonzero SBI morphism disappears while every original even periodicity arrow survives. -/
example (k : ℕ) : doubledDiagram ≠ 0 ∧ mapCoefficientHom reduction doubledDiagram = 0 ∧
    reduction.map (singleMixed.connesCyclicData.S (2 * k)) ≠ 0 := by
  refine ⟨doubledDiagram_ne_zero, map_doubledDiagram_zero, ?_⟩
  have hDegree : evenDegree 0 k = 2 * k := (evenDegree_eq 0 k).trans (Nat.zero_add _)
  exact Eq.mp (congrArg (fun n : ℕ => reduction.map (singleMixed.connesCyclicData.S n) ≠ 0)
    hDegree) (coefficient_S_even_ne_zero k)

end ConnesSBIPeriodicCoefficientControls
