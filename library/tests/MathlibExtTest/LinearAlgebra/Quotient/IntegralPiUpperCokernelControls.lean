/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCokernelNaturality
public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatTwoRelationTensorControls
public import Mathlib.Tactic.NormNum

/-!
# Actual integral indexed operator cokernel and scalar naturality

The original coordinate modulo four descends through both the actual matrix
relation and the actual upper coefficient range. It detects a nonzero class in
the original operator cokernel. The original Fin3 cokernel chart retains that
class, and the actual scalar-two presentation map has nonzero value two on it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.IntegralPiUpperCokernel

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationRange
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open NonflatTwoRelationTensorControls

/-- **The original coordinate modulo four kills the original matrix relation.**
Over \(\mathbb Z\), use \(V=\operatorname{Fin}2\to\mathbb Z\),
\(A=\operatorname{diag}(8,4)\), and coordinateFour \(v\mapsto v_1\bmod4\).
Every original \(A(v)\) has second coordinate divisible by four.

Source: derived here.
-/
private theorem coordinateFour_relation_zero (v : V) : coordinateFour (A v) = 0 := by
  simp [coordinateFour, A, matrixRelation, relationMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The actual upper coefficient range is killed by the original coordinate.**
For the original upperPair with coefficient matrix \(\left(\begin{smallmatrix}0&2\\0&0
\end{smallmatrix}\right)\), coordinateFour sends every coefficient image to zero.

Source: derived here.
-/
private theorem coordinateFour_upper_zero (v : V) :
    coordinateFour (coefficientEnd upperPair v) = 0 := by
  simp [coordinateFour, upperPair, upperCoefficient, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Original quotient coordinate modulo four.**
Let \(C=V/\operatorname{range}A\). Native liftQ of the actual coordinate gives
\(d:C\to_{\mathbb Z}\mathbb Z/4\mathbb Z\), retaining \(d([v])=v_1\bmod4\).

Source: derived here.
-/
def originalQuotientFour : C →ₗ[ℤ] ZMod 4 :=
  (LinearMap.range A).liftQ coordinateFour (by
    rintro v ⟨z, rfl⟩
    exact coordinateFour_relation_zero z)

/-- **Original quotient coordinate retains its actual representative.**
For \(v\in V\), the native map satisfies \(d([v])=\operatorname{coordinateFour}(v)\).

Source: derived here.
-/
@[simp]
theorem originalQuotientFour_mk (v : V) :
    originalQuotientFour (Submodule.Quotient.mk v) = coordinateFour v := rfl

/-- **The original quotient coordinate kills the actual upper operator range.**
For \(q\in C\) and \(b=\operatorname{relationQuotientEnd}(\operatorname{upperPair})\),
one has \(d(bq)=0\). This is proved on original matrix quotient representatives.

Source: derived here.
-/
theorem originalQuotientFour_upper_zero (q : C) :
    originalQuotientFour (relationQuotientEnd upperPair q) = 0 := by
  obtain ⟨v, rfl⟩ := (LinearMap.range A).mkQ_surjective q
  simp only [relationQuotientEnd_mk, originalQuotientFour_mk, coordinateFour_upper_zero]

/-- **Actual original upper-operator cokernel detector.**
For \(D=C/\operatorname{range}b\), native liftQ gives
\(\bar d:D\to_{\mathbb Z}\mathbb Z/4\mathbb Z\) with \(\bar d([q])=d(q)\).
The range being quotiented is the actual original upper coefficient range.

Source: derived here.
-/
def originalCokernelFour :
    (C ⧸ LinearMap.range (relationQuotientEnd upperPair)) →ₗ[ℤ] ZMod 4 :=
  (LinearMap.range (relationQuotientEnd upperPair)).liftQ originalQuotientFour (by
    rintro q ⟨z, rfl⟩
    exact originalQuotientFour_upper_zero z)

/-- **Actual original cokernel detector retains its original quotient class.**
For \(q\in C\), \(\bar d([q])=d(q)\), with the outer bracket modulo the actual
upper operator range and the inner module still \(C=V/\operatorname{range}A\).

Source: derived here.
-/
@[simp]
theorem originalCokernelFour_mk (q : C) :
    originalCokernelFour (Submodule.Quotient.mk q) = originalQuotientFour q := rfl

/-- **The original second-generator cokernel class is nonzero.**
For \(g_1=(0,1)\in V\), the actual class \([[g_1]]\in D\) is detected as
\(1\in\mathbb Z/4\mathbb Z\), so it is nonzero.

Source: derived here.
-/
theorem original_gen1_cokernel_nonzero :
    (Submodule.Quotient.mk (Submodule.Quotient.mk gen1 : C) :
      C ⧸ LinearMap.range (relationQuotientEnd upperPair)) ≠ 0 := by
  intro h
  have hd := congrArg originalCokernelFour h
  simp only [originalCokernelFour_mk, originalQuotientFour_mk,
    coordinateFour_gen1, map_zero] at hd
  exact one_ne_zero hd

/-- **Actual original Fin3 upper-action cokernel.**
Let \(C_3=(\operatorname{Fin}3\to V)/\operatorname{range} A_\Pi\), with \(A\)
in every factor. The actual upper family defines \(b_3\), and
\(D_3=C_3/\operatorname{range}b_3\) is its original coefficient-action cokernel.

Source: derived here.
-/
abbrev D₃ := (((Fin 3 → V) ⧸ LinearMap.range (LinearMap.piMap (fun _ : Fin 3 => A))) ⧸
  LinearMap.range (relationQuotientEnd
    (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair))))

/-- **Original indexed double-quotient class of the second generator.**
Define \(q_3=[[(g_1)_i]]\in D_3\) using the original matrix relation quotient
and then the actual upper coefficient range quotient.

Source: derived here.
-/
def q₃ : D₃ := Submodule.Quotient.mk
  (Submodule.Quotient.mk (fun _ : Fin 3 => gen1))

/-- **The actual indexed cokernel chart retains the original component class.**
For \(q_3\), the zero-th component of the earned original chart is
\([[g_1]]\in D\). This component is the original detected nonzero cokernel class.

Source: derived here.
-/
theorem q₃_component :
    piRelationCoefficientCokernelChart (fun _ : Fin 3 => A) (fun _ => upperPair) q₃ 0 =
      (Submodule.Quotient.mk (Submodule.Quotient.mk gen1 : C) :
        C ⧸ LinearMap.range (relationQuotientEnd upperPair)) := by
  simp only [q₃, piRelationCoefficientCokernelChart_mk, piRelationQuotientChart_mk]

/-- **The actual Fin3 operator cokernel class is nonzero.**
The original \(q_3\in D_3\) is nonzero because its earned zero-th chart
component is the original \([[g_1]]\ne0\) class, with no replacement model.

Source: derived here.
-/
theorem q₃_nonzero : q₃ ≠ 0 := by
  intro h
  have hc := congrArg (fun q =>
    piRelationCoefficientCokernelChart (fun _ : Fin 3 => A) (fun _ => upperPair) q 0) h
  rw [q₃_component, map_zero] at hc
  exact original_gen1_cokernel_nonzero hc

/-- **Actual scalar-two presentation and coefficient square.**
For the original \(A:V\to_{\mathbb Z}V\) and upperPair, both source and target
maps are \(g_2=f_2=2\,\mathrm{id}_V\). Their presentation and coefficient
squares follow from actual \(\mathbb Z\)-linearity, without an assumed comparison.

Source: derived here.
-/
private theorem scalarTwo_squares :
    ((2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)).comp A =
        A.comp ((2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)) ∧
    ((2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)).comp (coefficientEnd upperPair) =
      (coefficientEnd upperPair).comp ((2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)) := by
  constructor
  · apply LinearMap.ext
    intro v
    exact (A.map_smul (2 : ℤ) v).symm
  · apply LinearMap.ext
    intro v
    exact ((coefficientEnd upperPair).map_smul (2 : ℤ) v).symm

/-- **Original scalar-two map on the actual indexed operator cokernel.**
Let \(u_2:D_3\to_{\mathbb Z}D_3\) be piRelationCoefficientCokernelMap for
the actual constant presentation and upper coefficient family, with
\(f_i=g_i=2\,\mathrm{id}_V\). Its original squares are the earned scalarTwo_squares.

Source: derived here.
-/
def scalarTwoCokernelMap : D₃ →ₗ[ℤ] D₃ :=
  piRelationCoefficientCokernelMap (fun _ : Fin 3 => A) (fun _ => A)
    (fun _ => (2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V))
    (fun _ => (2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V))
    (fun _ => scalarTwo_squares.1) (fun _ => upperPair) (fun _ => upperPair)
    (fun _ => scalarTwo_squares.2)

/-- **The actual indexed cokernel naturality map retains the original scalar value.**
For \(q_3\), the earned zero-th component of \(u_2(q_3)\) is
\([[2g_1]]\in D\). This invokes the actual original cokernel-naturality API.

Source: derived here.
-/
theorem scalarTwo_component :
    piRelationCoefficientCokernelChart (fun _ : Fin 3 => A) (fun _ => upperPair)
      (scalarTwoCokernelMap q₃) 0 =
      (Submodule.Quotient.mk (Submodule.Quotient.mk ((2 : ℤ) • gen1) : C) :
        C ⧸ LinearMap.range (relationQuotientEnd upperPair)) := by
  simpa only [scalarTwoCokernelMap, q₃, piRelationQuotientChart_mk,
    presentationQuotientMap_mk, LinearMap.smul_apply, LinearMap.id_apply] using
    piRelationCoefficientCokernelChart_naturality_mk
      (fun _ : Fin 3 => A) (fun _ => A)
      (fun _ => (2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V))
      (fun _ => (2 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V))
      (fun _ => scalarTwo_squares.1) (fun _ => upperPair) (fun _ => upperPair)
      (fun _ => scalarTwo_squares.2) (Submodule.Quotient.mk (fun _ : Fin 3 => gen1)) 0

/-- **Original integral cokernel detector reads the actual scalar map as two.**
For the earned component and the actual original detector \(\bar d\),
\(\bar d(c(u_2(q_3))_0)=2\) in \(\mathbb Z/4\mathbb Z\).

Source: derived here.
-/
theorem scalarTwo_detector_value :
    originalCokernelFour
      (piRelationCoefficientCokernelChart (fun _ : Fin 3 => A) (fun _ => upperPair)
        (scalarTwoCokernelMap q₃) 0) = (2 : ZMod 4) := by
  rw [scalarTwo_component, originalCokernelFour_mk, originalQuotientFour_mk]
  simp only [map_smul, coordinateFour_gen1] <;> decide

/-- **The actual scalar-two indexed cokernel value is nonzero.**
The original \(u_2(q_3)\ne0\) because its actual zero-th component is detected
as \(2\ne0\) in \(\mathbb Z/4\mathbb Z\), retaining the original representative.

Source: derived here.
-/
theorem scalarTwo_actual_value_nonzero : scalarTwoCokernelMap q₃ ≠ 0 := by
  intro h
  have hd := congrArg (fun q => originalCokernelFour
    (piRelationCoefficientCokernelChart (fun _ : Fin 3 => A) (fun _ => upperPair) q 0)) h
  simp only [scalarTwo_detector_value, map_zero, Pi.zero_apply] at hd
  exact (by decide : (2 : ZMod 4) ≠ 0) hd

end MathlibExtTest.IntegralPiUpperCokernel
