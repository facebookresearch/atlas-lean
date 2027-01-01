/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentGroundTransport
public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialGroundTransport
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Nonzero actual differential tensors under canonical ground change

For the original square ℤ→ℤ/4 with polynomial targets, the real nested
tensor C7 tensor (C3 tensor dX_(C7)) maps to the nonzero generator
1 tensor dX_(C3). Native polynomial differential bases after the actual
augmentation prove nonvanishing. The semilinear map kills the nonzero
coefficient tensor C4 tensor dX_(C7).

A second original square evaluates the target polynomial variable at0;
the actual composite simplicial map satisfies the native scalar-extension
compositor equation. Original operators commute with the genuine B-linear
map, and the actual normalized chain map is constructed. No assertion
about higher quotient AQ vanishing or a derived flat comparison is made.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial TensorProduct ChangeOfRings

universe d

namespace CommAlgCat.CotangentGroundTransportTest

open CotangentGroundTransport

abbrev S := PolynomialRingArrowTest.S
abbrev sourceAlgebra : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ PolynomialRingArrowTest.P
abbrev targetAlgebra : CommAlgCat.{0} S := CommAlgCat.of S PolynomialRingArrowTest.Q

def actualSquare :
    (PolynomialRingArrowFixedGround.toArrow ℤ).obj sourceAlgebra ⟶
      (PolynomialRingArrowFixedGround.toArrow S).obj targetAlgebra :=
  PolynomialGroundTransportTest.originalSquare

def actualSimplicialMap := simplicialMap (k := ℤ) (A := sourceAlgebra)
  (K := S) (B := targetAlgebra) actualSquare

def actualChainMap := chainMap (k := ℤ) (A := sourceAlgebra)
  (K := S) (B := targetAlgebra) actualSquare

/-- The original nested coefficient tensor, with the actual scalar restriction. -/
def nestedTensor :
    ((canonicalSimplicial ℤ sourceAlgebra) ⋙
      ModuleCat.extendScalars actualSquare.right.hom).obj (op ⦋0⦌) := by
  let σ : sourceAlgebra →+* targetAlgebra :=
    coefficientRingMap (k := ℤ) (A := sourceAlgebra) (K := S) (B := targetAlgebra) actualSquare
  let T : ModuleCat.{0} targetAlgebra := ModuleCat.of targetAlgebra targetAlgebra
  let R : ModuleCat.{0} sourceAlgebra := (ModuleCat.restrictScalars σ).obj T
  letI : Module targetAlgebra R := T.isModule
  let N : ModuleCat.{0} sourceAlgebra := (canonicalSimplicial ℤ sourceAlgebra).obj (op ⦋0⦌)
  let c : R := MvPolynomial.C (7 : S)
  let ω : N := cotangentTensor ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
    (MvPolynomial.C (3 : ℤ)) (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra))
  exact (c ⊗ₜ[sourceAlgebra] ω : (ModuleCat.extendScalars σ).obj N)

def imageGenerator : (canonicalSimplicial S targetAlgebra).obj (op ⦋0⦌) :=
  cotangentTensor S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌))
    1 (MvPolynomial.X (MvPolynomial.C (3 : S) : targetAlgebra))

theorem nestedTensor_image : actualSimplicialMap.app (op ⦋0⦌) nestedTensor = imageGenerator := by
  have hc : coefficientRingMap actualSquare (MvPolynomial.C (3 : ℤ)) =
      (MvPolynomial.C (3 : S) : targetAlgebra) :=
    PolynomialRingArrow.polynomialMap_C (Int.castRingHom S) (fun x => x) 3
  have hmul : (MvPolynomial.C (7 : S) : targetAlgebra) *
      coefficientRingMap actualSquare (MvPolynomial.C (3 : ℤ)) = 1 := by
    rw [hc, ← map_mul, show (7 : S) * 3 = 1 by decide, map_one]
  have hp : PolynomialGroundTransport.ringMap actualSquare (op ⦋0⦌)
      (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra)) =
      MvPolynomial.X (MvPolynomial.C (3 : S) : targetAlgebra) :=
    PolynomialGroundTransportTest.actualVariableSeven_image
  have h := simplicialMap_tensor (k := ℤ) (A := sourceAlgebra) (K := S) (B := targetAlgebra)
    actualSquare (op ⦋0⦌) (MvPolynomial.C (7 : S)) (MvPolynomial.C (3 : ℤ))
      (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra))
  exact h.trans (congrArg₂
    (fun a p => cotangentTensor S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌)) a p)
      hmul hp)

/-- A native basis of the actual extended polynomial differential module. -/
def targetBasis : Module.Basis targetAlgebra targetAlgebra
    ((canonicalSimplicial S targetAlgebra).obj (op ⦋0⦌)) := by
  letI : Algebra (MvPolynomial targetAlgebra S) targetAlgebra :=
    cotangentAlgebra S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌))
  letI : IsScalarTower S (MvPolynomial targetAlgebra S) targetAlgebra :=
    cotangentScalarTower S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌))
  exact (KaehlerDifferential.mvPolynomialBasis S targetAlgebra).baseChange targetAlgebra

theorem imageGenerator_coordinate :
    targetBasis.repr imageGenerator (MvPolynomial.C (3 : S) : targetAlgebra) = 1 := by
  classical
  letI : Algebra (MvPolynomial targetAlgebra S) targetAlgebra :=
    cotangentAlgebra S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌))
  letI : IsScalarTower S (MvPolynomial targetAlgebra S) targetAlgebra :=
    cotangentScalarTower S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌))
  change ((KaehlerDifferential.mvPolynomialBasis S targetAlgebra).baseChange targetAlgebra).repr
    ((1 : targetAlgebra) ⊗ₜ[MvPolynomial targetAlgebra S]
      KaehlerDifferential.D S (MvPolynomial targetAlgebra S)
        (MvPolynomial.X (MvPolynomial.C (3 : S) : targetAlgebra)))
          (MvPolynomial.C (3 : S) : targetAlgebra) = 1
  rw [Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  simp

theorem imageGenerator_ne_zero : imageGenerator ≠ 0 := by
  intro h
  have hc := congrArg
    (fun x => targetBasis.repr x (MvPolynomial.C (3 : S) : targetAlgebra)) h
  rw [imageGenerator_coordinate, map_zero, Finsupp.zero_apply] at hc
  have hOne : (1 : targetAlgebra) = 0 := hc
  have hConstant : (1 : S) = 0 := by
    have hEval := congrArg (MvPolynomial.eval₂Hom (RingHom.id S) (fun _ : Unit => (0 : S))) hOne
    simpa only [map_one, map_zero] using hEval
  exact (by decide : (1 : S) ≠ 0) hConstant

/-- The actual input nested tensor is also nonzero, since its actual image is nonzero. -/
theorem nestedTensor_ne_zero : nestedTensor ≠ 0 := by
  intro h
  apply imageGenerator_ne_zero
  have hz : (actualSimplicialMap.app (op ⦋0⦌)).hom
      (0 : ((canonicalSimplicial ℤ sourceAlgebra) ⋙ ModuleCat.extendScalars actualSquare.right.hom).obj (op ⦋0⦌)) = 0 :=
    (actualSimplicialMap.app (op ⦋0⦌)).hom.map_zero
  exact nestedTensor_image.symm.trans
    ((congrArg (actualSimplicialMap.app (op ⦋0⦌)).hom h).trans hz)

def killedTensor : (canonicalSimplicial ℤ sourceAlgebra).obj (op ⦋0⦌) :=
  cotangentTensor ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
    (MvPolynomial.C (4 : ℤ))
    (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra))

def sourceBasis : Module.Basis sourceAlgebra sourceAlgebra
    ((canonicalSimplicial ℤ sourceAlgebra).obj (op ⦋0⦌)) := by
  letI : Algebra (MvPolynomial sourceAlgebra ℤ) sourceAlgebra :=
    cotangentAlgebra ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
  letI : IsScalarTower ℤ (MvPolynomial sourceAlgebra ℤ) sourceAlgebra :=
    cotangentScalarTower ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
  exact (KaehlerDifferential.mvPolynomialBasis ℤ sourceAlgebra).baseChange sourceAlgebra

theorem killedTensor_coordinate :
    sourceBasis.repr killedTensor (MvPolynomial.C (7 : ℤ) : sourceAlgebra) =
      MvPolynomial.C (4 : ℤ) := by
  classical
  letI : Algebra (MvPolynomial sourceAlgebra ℤ) sourceAlgebra :=
    cotangentAlgebra ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
  letI : IsScalarTower ℤ (MvPolynomial sourceAlgebra ℤ) sourceAlgebra :=
    cotangentScalarTower ℤ sourceAlgebra (presentation ℤ sourceAlgebra (op ⦋0⦌))
  change ((KaehlerDifferential.mvPolynomialBasis ℤ sourceAlgebra).baseChange sourceAlgebra).repr
    ((MvPolynomial.C (4 : ℤ) : sourceAlgebra) ⊗ₜ[MvPolynomial sourceAlgebra ℤ]
      KaehlerDifferential.D ℤ (MvPolynomial sourceAlgebra ℤ)
        (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra)))
          (MvPolynomial.C (7 : ℤ) : sourceAlgebra) = _
  rw [Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  simp

theorem killedTensor_ne_zero : killedTensor ≠ 0 := by
  intro h
  have hc := congrArg
    (fun x => sourceBasis.repr x (MvPolynomial.C (7 : ℤ) : sourceAlgebra)) h
  rw [killedTensor_coordinate, map_zero, Finsupp.zero_apply] at hc
  have hC : (MvPolynomial.C (4 : ℤ) : MvPolynomial Unit ℤ) = MvPolynomial.C (0 : ℤ) :=
    hc.trans (MvPolynomial.C.map_zero).symm
  have hfour : (4 : ℤ) = 0 := (MvPolynomial.C_injective Unit ℤ) hC
  exact (by decide : (4 : ℤ) ≠ 0) hfour

theorem killedTensor_image :
    coefficientMap (k := ℤ) (A := sourceAlgebra) (K := S) (B := targetAlgebra)
      actualSquare (op ⦋0⦌) killedTensor = 0 := by
  have hc : coefficientRingMap actualSquare (MvPolynomial.C (4 : ℤ)) = (0 : targetAlgebra) := by
    have hC : PolynomialRingArrow.polynomialMap (Int.castRingHom S) (id : Unit → Unit)
        (MvPolynomial.C (4 : ℤ)) = (MvPolynomial.C (4 : S) : MvPolynomial Unit S) :=
      PolynomialRingArrow.polynomialMap_C (X := Unit) (Y := Unit)
        (Int.castRingHom S) (id : Unit → Unit) 4
    exact hC.trans (show (MvPolynomial.C (4 : S) : targetAlgebra) = 0 by
      change MvPolynomial.C (0 : S) = 0
      exact map_zero _)
  have h := coefficientMap_tensor (k := ℤ) (A := sourceAlgebra) (K := S) (B := targetAlgebra)
    actualSquare (op ⦋0⦌) (MvPolynomial.C (4 : ℤ))
      (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra))
  exact h.trans ((congrArg
    (fun a => cotangentTensor S targetAlgebra (presentation S targetAlgebra (op ⦋0⦌)) a
      (PolynomialGroundTransport.ringMap actualSquare (op ⦋0⦌)
        (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra)))) hc).trans
      (by
        let P := presentation S targetAlgebra (op ⦋0⦌)
        letI : Algebra P.left targetAlgebra := cotangentAlgebra S targetAlgebra P
        let q : P.left := PolynomialGroundTransport.ringMap actualSquare (op ⦋0⦌)
          (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : sourceAlgebra))
        change (0 : targetAlgebra) ⊗ₜ[P.left] KaehlerDifferential.D S P.left q = 0
        exact TensorProduct.zero_tmul (R := P.left) targetAlgebra
          (KaehlerDifferential.D S P.left q)))

theorem actualAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    ((canonicalSimplicial ℤ sourceAlgebra) ⋙ ModuleCat.extendScalars actualSquare.right.hom).map θ ≫
      actualSimplicialMap.app j =
        actualSimplicialMap.app i ≫ (canonicalSimplicial S targetAlgebra).map θ :=
  actualSimplicialMap.naturality θ

def evaluatedAlgebra : CommAlgCat.{0} S := CommAlgCat.of S S

def evaluationSquare :
    (PolynomialRingArrowFixedGround.toArrow S).obj targetAlgebra ⟶
      (PolynomialRingArrowFixedGround.toArrow S).obj evaluatedAlgebra :=
  PolynomialGroundTransport.originalSquare (RingHom.id S)
    (MvPolynomial.eval₂Hom (RingHom.id S) (fun _ : Unit => (0 : S))) (by
      ext r
      exact (MvPolynomial.eval₂Hom_C _ _ r).symm)

def actualCompositeSimplicialMap := simplicialMap
  (k := ℤ) (A := sourceAlgebra) (K := S) (B := evaluatedAlgebra)
  (actualSquare ≫ evaluationSquare)

/-- Two genuine original maps satisfy the native scalar-extension coherence equation. -/
theorem actualComposite_coherence :
    actualCompositeSimplicialMap =
      Functor.whiskerLeft (canonicalSimplicial ℤ sourceAlgebra)
        (ModuleCat.extendScalarsComp actualSquare.right.hom evaluationSquare.right.hom).hom ≫
      (Functor.associator (canonicalSimplicial ℤ sourceAlgebra)
        (ModuleCat.extendScalars actualSquare.right.hom)
        (ModuleCat.extendScalars evaluationSquare.right.hom)).inv ≫
      Functor.whiskerRight actualSimplicialMap
        (ModuleCat.extendScalars evaluationSquare.right.hom) ≫
      simplicialMap evaluationSquare :=
  simplicialMap_comp (k := ℤ) (A := sourceAlgebra) (B := targetAlgebra)
    (C := evaluatedAlgebra) actualSquare evaluationSquare

/-- Nonidentity evaluation ℤ[X]→ℤ/4 reuses the existing whole fixed-ground simplicial map. -/
theorem originalEvaluation_simplicial_agreement :
    simplicialMap ((PolynomialRingArrowFixedGround.toArrow ℤ).map
      PolynomialRingArrowFixedGroundTest.originalAlgebraMap) =
        cotangentCanonicalSimplicialTargetMap ℤ
          PolynomialRingArrowFixedGroundTest.originalAlgebraMap :=
  simplicialMap_fixed_ground PolynomialRingArrowFixedGroundTest.originalAlgebraMap

/-- The same original evaluation map also reuses the existing normalized chain map. -/
theorem originalEvaluation_chain_agreement :
    chainMap ((PolynomialRingArrowFixedGround.toArrow ℤ).map
      PolynomialRingArrowFixedGroundTest.originalAlgebraMap) =
        cotangentCanonicalChainTargetMap ℤ
          PolynomialRingArrowFixedGroundTest.originalAlgebraMap :=
  chainMap_fixed_ground PolynomialRingArrowFixedGroundTest.originalAlgebraMap

/-- Native derived images agree for that genuine original nonidentity evaluation. -/
theorem originalEvaluation_derived_agreement
    [HasDerivedCategory.{d} (ModuleCat.{0} PolynomialRingArrowFixedGroundTest.algebra)] :
    derivedMap ((PolynomialRingArrowFixedGround.toArrow ℤ).map
      PolynomialRingArrowFixedGroundTest.originalAlgebraMap) =
        cotangentDerivedTargetMap ℤ PolynomialRingArrowFixedGroundTest.originalAlgebraMap :=
  derivedMap_fixed_ground PolynomialRingArrowFixedGroundTest.originalAlgebraMap

end CommAlgCat.CotangentGroundTransportTest

end
