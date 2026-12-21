/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.DivisionRing.RegularRepresentation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Concrete right actions and nonidentity regular matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators Matrix
open Module

namespace RegularRepresentationSmoke

private def conjugateCoordinates : ℂ →+* (Fin 2 → ℂ) where
  toFun z := ![z, star z]
  map_zero' := by ext k; fin_cases k <;> simp
  map_one' := by ext k; fin_cases k <;> simp
  map_add' z w := by ext k; fin_cases k <;> simp
  map_mul' z w := by ext k; fin_cases k <;> simp

private def conjugateDiagonal : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.diagonalRingHom (Fin 2) ℂ).comp conjugateCoordinates

private theorem conjugateDiagonal_I :
    conjugateDiagonal Complex.I = Matrix.diagonal ![Complex.I, -Complex.I] := by
  change Matrix.diagonal ![Complex.I, star Complex.I] = _
  simp [Complex.star_def]

private def upperCorner : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

section NoncentralRightAction

local instance : SMul ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  conjugateDiagonal.rightModule.toDistribMulAction.toMulAction.toSemigroupAction.toSMul

-- The noncentral coefficient embedding makes the side of multiplication observable.
example :
    letI := conjugateDiagonal.rightModule
    (Complex.I • upperCorner) 0 1 = -Complex.I ∧
      (conjugateDiagonal Complex.I * upperCorner) 0 1 = Complex.I := by
  let := conjugateDiagonal.rightModule
  constructor
  · rw [RingHom.rightModule_smul conjugateDiagonal, conjugateDiagonal_I,
      Matrix.mul_diagonal]
    simp [upperCorner]
  · rw [conjugateDiagonal_I, Matrix.diagonal_mul]
    simp [upperCorner]

end NoncentralRightAction

private abbrev realEmbedding : ℝ →+* ℂ := Complex.ofRealHom

private def stockComplexCoordinates : ℂ ≃+ (Fin 2 → ℝ) :=
  Complex.basisOneI.equivFun.toAddEquiv

private theorem stockComplexCoordinates_apply (z : ℂ) :
    stockComplexCoordinates z = ![z.re, z.im] := rfl

private theorem stockComplexCoordinates_right_mul (r : ℝ) (z : ℂ) :
    stockComplexCoordinates (z * (r : ℂ)) = r • stockComplexCoordinates z := by
  change Complex.basisOneI.equivFun (z * (r : ℂ)) =
    r • Complex.basisOneI.equivFun z
  simpa only [Complex.real_smul, mul_comm] using
    Complex.basisOneI.equivFun.map_smul r z

private theorem stockComplexCoordinates_symm_single (k : Fin 2) :
    stockComplexCoordinates.symm (Pi.single k 1) = ![1, Complex.I] k := by
  change Complex.basisOneI.equivFun.symm (Pi.single k 1) = ![1, Complex.I] k
  rw [Basis.equivFun_symm_apply]
  fin_cases k <;> simp [Complex.coe_basisOneI, Fin.sum_univ_two, Pi.single_apply]

-- Keep the stock basis data, and prove linearity for the actual right-action factory.
private def rightComplexCoordinates :
    letI := realEmbedding.rightModule
    ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := by
  letI := realEmbedding.rightModule
  letI : SMul ℝ ℂ :=
    realEmbedding.rightModule.toDistribMulAction.toMulAction.toSemigroupAction.toSMul
  refine { stockComplexCoordinates with map_smul' := ?_ }
  intro r z
  change stockComplexCoordinates (z * (r : ℂ)) = r • stockComplexCoordinates z
  exact stockComplexCoordinates_right_mul r z

private def realRightBasis :
    letI := realEmbedding.rightModule
    Basis (Fin 2) ℝ ℂ := by
  letI := realEmbedding.rightModule
  exact Basis.ofEquivFun rightComplexCoordinates

section RealCoordinates

local instance : Module ℝ ℂ := realEmbedding.rightModule

local instance : SMul ℝ ℂ :=
  realEmbedding.rightModule.toDistribMulAction.toMulAction.toSemigroupAction.toSMul

private theorem realRightBasis_coordinates (z : ℂ) :
    realRightBasis.equivFun z = ![z.re, z.im] := by
  rw [realRightBasis, Basis.equivFun_ofEquivFun]
  change stockComplexCoordinates z = ![z.re, z.im]
  exact stockComplexCoordinates_apply z

private theorem realRightBasis_repr (z : ℂ) (k : Fin 2) :
    realRightBasis.repr z k = ![z.re, z.im] k := by
  simpa only [Basis.equivFun_apply] using congrFun (realRightBasis_coordinates z) k

private theorem realRightBasis_apply (k : Fin 2) :
    realRightBasis k = ![1, Complex.I] k := by
  change (Basis.ofEquivFun rightComplexCoordinates) k = _
  rw [Basis.coe_ofEquivFun]
  change stockComplexCoordinates.symm (Pi.single k 1) = ![1, Complex.I] k
  exact stockComplexCoordinates_symm_single k

private def complexTuple : Fin 2 → ℂ := ![1 + 2 * Complex.I, 3 - 4 * Complex.I]

private def coordinateTuple : Fin 2 × Fin 2 → ℝ :=
  fun p => !![1, 2; 3, -4] p.1 p.2

private theorem tuple_coordinates :
    realEmbedding.rightCoordinates realRightBasis (Fin 2) complexTuple = coordinateTuple := by
  funext p
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    norm_num [RingHom.rightCoordinates_apply, realRightBasis_repr, complexTuple,
      coordinateTuple, Complex.mul_re, Complex.mul_im]

-- Both directions use independent, nonsymmetric real and imaginary coordinates.
example :
    realEmbedding.rightCoordinates realRightBasis (Fin 2) complexTuple = coordinateTuple ∧
      (realEmbedding.rightCoordinates realRightBasis (Fin 2)).symm coordinateTuple =
        complexTuple := by
  constructor
  · exact tuple_coordinates
  · rw [← tuple_coordinates, LinearEquiv.symm_apply_apply]

private def complexMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 2, 0]

example :
    Matrix.leftRegular realEmbedding complexMatrix complexTuple =
      ![4 + 3 * Complex.I, 2 + 4 * Complex.I] := by
  rw [Matrix.leftRegular_apply]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexMatrix, complexTuple,
      Complex.mul_re, Complex.mul_im]

-- Right multiplication by i rotates each real/imaginary coordinate pair.
example :
    letI := realEmbedding.rightCoordinateModule realRightBasis (Fin 2)
    (MulOpposite.op Complex.I • coordinateTuple) (0, 0) = -2 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (0, 1) = 1 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (1, 0) = 4 ∧
      (MulOpposite.op Complex.I • coordinateTuple) (1, 1) = 3 := by
  let := realEmbedding.rightCoordinateModule realRightBasis (Fin 2)
  have haction : MulOpposite.op Complex.I • coordinateTuple =
      realEmbedding.rightCoordinates realRightBasis (Fin 2)
        (fun i => complexTuple i * Complex.I) := by
    rw [← tuple_coordinates, RingHom.rightCoordinateModule_smul,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [haction]
  norm_num [RingHom.rightCoordinates_apply, realRightBasis_repr, complexTuple,
    Complex.mul_re, Complex.mul_im]

example :
    Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (0, 0) (1, 1) = -1 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (0, 1) (1, 0) = 1 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (1, 0) (0, 0) = 2 ∧
      Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix
        (1, 1) (0, 1) = 2 := by
  norm_num [Matrix.regularRepresentationWithBasis_apply, realRightBasis_repr,
    realRightBasis_apply, complexMatrix,
    Complex.mul_re, Complex.mul_im]

-- The imaginary basis vector in the second tuple slot maps to minus the first real vector.
example :
    Matrix.regularRepresentationWithBasis realEmbedding realRightBasis complexMatrix *ᵥ
        Pi.single (1, 1) 1 = Pi.single (0, 0) (-1) := by
  simp only [Matrix.mulVec_single]
  funext p
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.regularRepresentationWithBasis_apply, realRightBasis_repr,
      realRightBasis_apply, complexMatrix, Pi.single_apply,
      Complex.mul_re, Complex.mul_im]

example :
    realEmbedding.rightCoordinates realRightBasis (Fin 0) (0 : Fin 0 → ℂ) = 0 := by
  exact map_zero _

end RealCoordinates

private def dimensionBasis :
    letI := (RingHom.id ℂ).rightModule
    Basis (Fin 1) ℂ ℂ :=
  (AlgHom.id ℂ ℂ).rightSubfieldBasis (d := 1) (by decide) (by simp) (by simp)

private def dimensionRepresentation :
    Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.regularRepresentation (AlgHom.id ℂ ℂ) (d := 1)
    (by decide) (by simp) (by simp)

private theorem dimensionRepresentation_entry
    (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    dimensionRepresentation A (i, 0) (j, 0) = A i j := by
  let := (RingHom.id ℂ).rightModule
  let : Module ℂ (Fin 1 → ℂ) :=
    @Pi.Function.module (Fin 1) ℂ ℂ _ _ Semiring.toModule
  let b := dimensionBasis
  change Matrix.regularRepresentationWithBasis (RingHom.id ℂ) b A (i, 0) (j, 0) = _
  rw [Matrix.regularRepresentationWithBasis_apply]
  have hlinear := congrArg (fun x : Fin 1 → ℂ => x 0)
    (b.equivFun.map_smul' (A i j) (b 0))
  change b.equivFun (b 0 * A i j) 0 = A i j * b.equivFun (b 0) 0 at hlinear
  simpa only [Basis.equivFun_self, ite_true, mul_one, mul_comm] using hlinear

-- The dimensions are proved from the stock field; no chosen-basis certificate is an input.
example :
    letI := (RingHom.id ℂ).rightModule
    dimensionBasis.equivFun (dimensionBasis 0) 0 = 1 ∧ dimensionBasis 0 ≠ 0 := by
  let := (RingHom.id ℂ).rightModule
  constructor
  · simp [Basis.equivFun_self]
  · exact dimensionBasis.ne_zero 0

example :
    dimensionRepresentation complexMatrix =
      fun p q => complexMatrix p.1 q.1 := by
  funext p q
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  fin_cases k
  fin_cases l
  exact dimensionRepresentation_entry complexMatrix i j

end RegularRepresentationSmoke
