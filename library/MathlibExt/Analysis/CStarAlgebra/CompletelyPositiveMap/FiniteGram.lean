/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.NormNum

/-!
# Positive matrix quadratic forms and completely positive finite Gram sums

A finite C-star matrix is positive exactly when all its coefficient quadratic
forms are nonnegative in any lawful coefficient order. Applying an ordinary
completely positive map to the actual Gram matrix yields the finite Gram inequality.

No coefficient unit, nonempty index, norm bound, separability, replacement
matrix cone or tensor model is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators CStarAlgebra

namespace CStarMatrix

universe uB uI

section Algebraic

variable {B : Type uB} [NonUnitalSemiring B] [StarRing B]
variable {I : Type uI} [Fintype I]

private theorem quadraticForm_star_mul_self (R : CStarMatrix I I B) (b : I → B) :
    (∑ i, ∑ j, star (b i) * (star R * R) i j * b j) =
      ∑ k, star (∑ i, R k i * b i) * (∑ j, R k j * b j) := by
  classical
  have hentry (i j : I) :
      star (b i) * (star R * R) i j * b j =
        ∑ k, star (b i) * (star (R k i) * R k j) * b j := by
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrow (k : I) :
      (∑ i, ∑ j, star (b i) * (star (R k i) * R k j) * b j) =
        star (∑ i, R k i * b i) * (∑ j, R k j * b j) := by
    rw [star_sum, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul, mul_assoc]
  calc
    (∑ i, ∑ j, star (b i) * (star R * R) i j * b j) =
        ∑ i, ∑ j, ∑ k, star (b i) * (star (R k i) * R k j) * b j :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hentry i j
    _ = ∑ i, ∑ k, ∑ j, star (b i) * (star (R k i) * R k j) * b j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, star (b i) * (star (R k i) * R k j) * b j :=
      Finset.sum_comm
    _ = ∑ k, star (∑ i, R k i * b i) * (∑ j, R k j * b j) :=
      Finset.sum_congr rfl fun k _ => hrow k

end Algebraic

variable {B : Type uB} [NonUnitalCStarAlgebra B]
variable [PartialOrder B] [StarOrderedRing B]
variable {I : Type uI} [Fintype I]

/-- **Positive matrix quadratic form.** Let `B` be a nonunital complex C*-algebra with a
star-compatible
partial order, let `I` be finite, let `P` be a positive `I × I` C*-matrix over `B`, and let `b : I →
B`. Then `∑ i j, bᵢ* Pᵢⱼ bⱼ ≥ 0`. The empty index type is allowed. -/
theorem quadraticForm_nonneg (P : CStarMatrix I I B) (hP : 0 ≤ P) (b : I → B) :
    0 ≤ ∑ i, ∑ j, star (b i) * P i j * b j := by
  classical
  rw [StarOrderedRing.nonneg_iff] at hP
  refine AddSubmonoid.closure_induction (fun Q hQ => ?_) ?_
    (fun P Q _ _ ihP ihQ => ?_) hP
  · obtain ⟨R, rfl⟩ := hQ
    rw [quadraticForm_star_mul_self]
    exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _
  · simp only [CStarMatrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, le_refl]
  · have hsum : (∑ i, ∑ j, star (b i) * (P + Q) i j * b j) =
        (∑ i, ∑ j, star (b i) * P i j * b j) +
          (∑ i, ∑ j, star (b i) * Q i j * b j) := by
      simp only [CStarMatrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    exact add_nonneg ihP ihQ

section MatrixCriterion

private local instance matrixRealModule : Module ℝ (CStarMatrix I I B) :=
  Module.complexToReal (CStarMatrix I I B)

private local instance matrixRealTower :
    IsScalarTower ℝ (CStarMatrix I I B) (CStarMatrix I I B) :=
  IsScalarTower.complexToReal

private local instance matrixRealCommutes :
    SMulCommClass ℝ (CStarMatrix I I B) (CStarMatrix I I B) :=
  SMulCommClass.complexToReal

section OrderFreeCoefficientForms

omit [PartialOrder B] [StarOrderedRing B]

/-- The actual coefficient sesquilinear form of the canonical C-star matrix. -/
private def coefficientForm (P : CStarMatrix I I B) (b c : I → B) : B :=
  ∑ i : I, ∑ j : I, star (b i) * P i j * c j

private theorem coefficientForm_add_left (P : CStarMatrix I I B) (b c d : I → B) :
    coefficientForm P (b + c) d = coefficientForm P b d + coefficientForm P c d := by
  simp only [coefficientForm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private theorem coefficientForm_add_right (P : CStarMatrix I I B) (b c d : I → B) :
    coefficientForm P b (c + d) = coefficientForm P b c + coefficientForm P b d := by
  simp only [coefficientForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem coefficientForm_smul_left (P : CStarMatrix I I B) (r : ℂ) (b c : I → B) :
    coefficientForm P (r • b) c = star r • coefficientForm P b c := by
  simp only [coefficientForm, Pi.smul_apply, star_smul, smul_mul_assoc, Finset.smul_sum]

private theorem coefficientForm_smul_right (P : CStarMatrix I I B) (r : ℂ) (b c : I → B) :
    coefficientForm P b (r • c) = r • coefficientForm P b c := by
  simp only [coefficientForm, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

private theorem coefficientForm_star (P : CStarMatrix I I B) (b c : I → B) :
    coefficientForm (star P) b c = star (coefficientForm P c b) := by
  classical
  simp only [coefficientForm, CStarMatrix.star_apply, star_sum, star_mul, star_star,
    mul_assoc]
  rw [Finset.sum_comm]

private theorem coefficientForm_sub (P Q : CStarMatrix I I B) (b c : I → B) :
    coefficientForm (P - Q) b c = coefficientForm P b c - coefficientForm Q b c := by
  simp only [coefficientForm, CStarMatrix.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

/-- Complex polarization uses the actual coefficients; no unit of B is needed. -/
private theorem coefficientForm_eq_zero_of_diagonal_eq_zero (P : CStarMatrix I I B)
    (h : ∀ b : I → B, coefficientForm P b b = 0) (b c : I → B) :
    coefficientForm P b c = 0 := by
  have hCross : coefficientForm P b c + coefficientForm P c b = 0 := by
    have hAdd := h (b + c)
    simpa only [coefficientForm_add_left, coefficientForm_add_right, h b, h c,
      zero_add, add_zero, add_comm] using hAdd
  have hImag : Complex.I • coefficientForm P b c +
      star Complex.I • coefficientForm P c b = 0 := by
    have hAdd := h (b + Complex.I • c)
    simpa only [coefficientForm_add_left, coefficientForm_add_right,
      coefficientForm_smul_left, coefficientForm_smul_right, h b, h c,
      smul_zero, zero_add, add_zero, add_comm] using hAdd
  have hStarI : star Complex.I = -Complex.I := by simp
  have hDifference : coefficientForm P b c - coefficientForm P c b = 0 := by
    have hScalar : Complex.I •
        (coefficientForm P b c - coefficientForm P c b) = 0 := by
      rw [smul_sub]
      simpa only [sub_eq_add_neg, hStarI, neg_smul] using hImag
    exact (smul_eq_zero.mp hScalar).resolve_left (by
      intro hI
      have hIm := congrArg Complex.im hI
      norm_num at hIm)
  have hEqual := sub_eq_zero.mp hDifference
  have hTwo : (2 : ℂ) • coefficientForm P b c = 0 := by
    simpa only [← hEqual, two_smul] using hCross
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

/-- Proper-star cancellation recovers all entries, including without coefficient units. -/
private theorem matrix_eq_zero_of_coefficientForm_eq_zero (P : CStarMatrix I I B)
    (h : ∀ b c : I → B, coefficientForm P b c = 0) : P = 0 := by
  classical
  have hEntry (i j : I) (x y : B) : star x * P i j * y = 0 := by
    have hSum : (∑ k : I, star (if k = i then x else 0) * P k j * y) = 0 := by
      simpa [coefficientForm, Pi.single_apply, mul_ite] using
        h (Pi.single i x) (Pi.single j y)
    rw [Finset.sum_eq_single i] at hSum
    · simpa using hSum
    · intro k _ hki
      simp [hki]
    · simp
  apply CStarMatrix.ext
  intro i j
  let u : B := P i j * star (P i j)
  have hSquare : star u * u = 0 := by
    simpa only [u, mul_assoc] using hEntry i j u (star (P i j))
  have hu : u = 0 := star_mul_self_eq_zero.mp hSquare
  exact mul_star_self_eq_zero.mp hu

end OrderFreeCoefficientForms

private theorem matrix_isSelfAdjoint_of_coefficientForm_nonneg (P : CStarMatrix I I B)
    (h : ∀ b : I → B, 0 ≤ coefficientForm P b b) : IsSelfAdjoint P := by
  have hDiagonal (b : I → B) : coefficientForm (P - star P) b b = 0 := by
    rw [coefficientForm_sub, coefficientForm_star, (h b).isSelfAdjoint.star_eq, sub_self]
  have hZero : P - star P = 0 :=
    matrix_eq_zero_of_coefficientForm_eq_zero _
      (coefficientForm_eq_zero_of_diagonal_eq_zero _ hDiagonal)
  exact (sub_eq_zero.mp hZero).symm

/-- Positive canonical matrix diagonals are actual nonnegative coefficients. -/
private theorem matrix_diagonal_nonneg (P : CStarMatrix I I B) (hP : 0 ≤ P) (j : I) :
    0 ≤ P j j := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  rw [hS, CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply]
  exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _

/-- A positive canonical finite matrix with zero diagonal is zero, even over nonunital B. -/
private theorem matrix_eq_zero_of_nonneg_of_diagonal_eq_zero (P : CStarMatrix I I B)
    (hP : 0 ≤ P) (hDiagonal : ∀ j : I, P j j = 0) : P = 0 := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  have hSZero : S = 0 := by
    apply CStarMatrix.ext
    intro i j
    have hSum : (∑ k : I, star (S k j) * S k j) = 0 := by
      simpa only [hS, CStarMatrix.mul_apply, CStarMatrix.star_apply] using hDiagonal j
    have hTerm : star (S i j) * S i j ≤ 0 := by
      calc
        star (S i j) * S i j ≤ ∑ k : I, star (S k j) * S k j :=
          Finset.single_le_sum (f := fun k : I => star (S k j) * S k j)
            (fun k _ => star_mul_self_nonneg (S k j)) (Finset.mem_univ i)
        _ = 0 := hSum
    exact star_mul_self_eq_zero.mp (le_antisymm hTerm (star_mul_self_nonneg _))
  rw [hS, hSZero, star_zero, zero_mul]

omit [PartialOrder B] [StarOrderedRing B] in
private theorem coefficientForm_column (P Q : CStarMatrix I I B) (k : I) :
    coefficientForm P (fun i => Q i k) (fun i => Q i k) = (star Q * P * Q) k k := by
  classical
  simp only [coefficientForm, CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- A finite C*-matrix over a nonunital complex C*-algebra with a star-compatible partial order
is positive if every coefficient quadratic form is nonnegative. The actual coefficient norm,
arbitrary finite index universe, zero algebra and empty index type are retained. -/
theorem nonneg_of_quadraticForm_nonneg (P : CStarMatrix I I B)
    (h : ∀ b : I → B, 0 ≤ ∑ i, ∑ j, star (b i) * P i j * b j) : 0 ≤ P := by
  classical
  have hForm : ∀ b : I → B, 0 ≤ coefficientForm P b b := h
  have hSelf := matrix_isSelfAdjoint_of_coefficientForm_nonneg P hForm
  let N : CStarMatrix I I B := P⁻
  have hN : 0 ≤ N := CFC.negPart_nonneg P
  have hNStar : star N = N := hN.isSelfAdjoint.star_eq
  have hConjugate : star N * P * N = -(N * N * N) := by
    have hOrthogonal : N * P⁺ = 0 := CFC.negPart_mul_posPart P
    calc
      star N * P * N = N * (P⁺ - N) * N := by
        rw [hNStar]
        exact congrArg (fun Q : CStarMatrix I I B => N * Q * N)
          (CFC.posPart_sub_negPart P hSelf).symm
      _ = -(N * N * N) := by
        rw [mul_sub, sub_mul, hOrthogonal, zero_mul, zero_sub]
  have hCube : 0 ≤ N * N * N := by
    rw [← CFC.nnrpow_three N hN]
    exact CFC.nnrpow_nonneg
  have hCubeDiagonal (k : I) : (N * N * N) k k = 0 := by
    have hTest := hForm (fun i => N i k)
    rw [coefficientForm_column, hConjugate] at hTest
    change 0 ≤ -((N * N * N) k k) at hTest
    exact le_antisymm (neg_nonneg.mp hTest) (matrix_diagonal_nonneg _ hCube k)
  have hCubeZero : N * N * N = 0 :=
    matrix_eq_zero_of_nonneg_of_diagonal_eq_zero _ hCube hCubeDiagonal
  have hSquare : star (N * N) * (N * N) = 0 := by
    simpa only [star_mul, hNStar, mul_assoc, mul_zero] using
      congrArg (fun Q : CStarMatrix I I B => N * Q) hCubeZero
  have hNN : N * N = 0 := star_mul_self_eq_zero.mp hSquare
  have hNZero : N = 0 := by
    apply star_mul_self_eq_zero.mp
    simpa only [hNStar] using hNN
  exact (CFC.negPart_eq_zero_iff P hSelf).mp hNZero

/-- Positivity of a finite C*-matrix is equivalent to nonnegativity of all its actual coefficient
quadratic forms. This uses the caller's star-compatible coefficient order and includes empty
indices. -/
theorem nonneg_iff_quadraticForm_nonneg (P : CStarMatrix I I B) :
    0 ≤ P ↔ ∀ b : I → B, 0 ≤ ∑ i, ∑ j, star (b i) * P i j * b j := by
  constructor
  · intro hP b
    exact quadraticForm_nonneg P hP b
  · exact nonneg_of_quadraticForm_nonneg P

end MatrixCriterion

/-- **Positivity of a finite Gram matrix.** For a nonunital complex C*-algebra `B` with a
star-compatible partial order, a finite index type `I`, and `a : I → B`, the C*-matrix with entries
`aᵢ* aⱼ` is positive. No unit or nonempty index is required. -/
theorem gram_nonneg (a : I → B) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => star (a i) * a j) := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · apply le_of_eq
    apply CStarMatrix.ext
    intro i j
    exact (hI.false i).elim
  · obtain ⟨i0⟩ := hI
    let R : CStarMatrix I I B :=
      CStarMatrix.ofMatrix (Matrix.of fun k j => if k = i0 then a j else 0)
    have hRR :
        star R * R = CStarMatrix.ofMatrix (Matrix.of fun i j => star (a i) * a j) := by
      apply CStarMatrix.ext
      intro i j
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, R,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      have hterm (k : I) :
          star (if k = i0 then a i else 0) * (if k = i0 then a j else 0) =
            if k = i0 then star (a i) * a j else 0 := by
        by_cases hk : k = i0 <;> simp [hk]
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      rw [Finset.sum_ite_eq' _ i0 (fun _ => star (a i) * a j)]
      simp
    rw [← hRR]
    exact star_mul_self_nonneg R

end CStarMatrix

namespace CompletelyPositiveMap

universe uA uB uI

variable {A : Type uA} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {B : Type uB} [NonUnitalCStarAlgebra B]
variable [PartialOrder B] [StarOrderedRing B]
variable {I : Type uI} [Fintype I]

/-- **Finite Gram inequality for CP maps.** For nonunital complex C*-algebras `A,B` with
star-compatible
partial orders, a completely positive map `φ : A → B`, a finite index type `I`, and families `a : I
→ A`, `b : I → B`, `∑ i j, bᵢ* φ(aᵢ* aⱼ) bⱼ ≥ 0` in `B`. This includes the empty family. -/
theorem finite_gram_nonneg (phi : A →CP B) (a : I → A) (b : I → B) :
    0 ≤ ∑ i, ∑ j, star (b i) * phi (star (a i) * a j) * b j := by
  let G : CStarMatrix I I A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => star (a i) * a j)
  have hG : 0 ≤ G := CStarMatrix.gram_nonneg a
  have hP : 0 ≤ G.map phi := phi.map_cstarMatrix_nonneg G hG
  have h := CStarMatrix.quadraticForm_nonneg (G.map phi) hP b
  simpa only [G, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply] using h

end CompletelyPositiveMap
