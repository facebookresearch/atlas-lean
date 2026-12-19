/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PrincipalCrossedIdealCoefficients
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.NoncommRing

/-!
# Original kernel-unit gauges change crossed coefficients by actual principal differences

The actual kernel-unit equivalence sends b to the original unit 1+b.
Its native conjugation of a unit-group lift changes the crossed coefficient by
b-v(x)bv(x)^{-1}. The proof uses actual square-zero ideal products and original unit order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **An original ideal coefficient gives an actual kernel-unit gauge of a lift.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\)
with all pairwise products zero, \(b\in I\), and \(m:G\to R^\times\).
The native kernel-unit equivalence gives \(u_b=1+b\), with inverse \(1-b\).
Define
\[\Gamma_b(m)(x)=u_bm(x)u_b^{-1}.\]
This is the actual native group conjugation composed with the original lift.

Source: derived here.
-/
def originalUnitGroupKernelGauge (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (b : I) (m : G →* Rˣ) : G →* Rˣ :=
  (MulAut.conj (squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd b)).val).
    toMonoidHom.comp m

/-- **The original kernel-unit gauge retains the original quotient-lift fiber.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
Since \(u_b\) reduces to one,
\[\overline{\Gamma_b(m)(x)}=\overline{v(x)}\quad(x\in G).\]
The same original quotient representation is retained.

Source: derived here.
-/
theorem originalUnitGroupKernelGauge_reduction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (b : I) (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) (x : G) :
    idealUnitReduction I (originalUnitGroupKernelGauge I hI b m x) =
      idealUnitReduction I (v x) := by
  let u := squareZeroIdealKernelUnitsEquiv I hI (Multiplicative.ofAdd b)
  have hu : idealUnitReduction I u.val = 1 := u.property
  change idealUnitReduction I (u.val * m x * u.val⁻¹) = idealUnitReduction I (v x)
  simp only [map_mul, map_inv, hu, inv_one, one_mul, mul_one, hm x]

/-- **Actual crossed coefficients are translated by the original principal coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.
For \(a\in Z_v\), define
\[T_b(a)=a+d_vb,\qquad (T_ba)(x)=a(x)+b-v(x)bv(x)^{-1}.\]
This is addition in the native crossed-coefficient subgroup, with its laws already earned.

Source: derived here.
-/
def originalCrossedIdealGaugeTranslation (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (b : I) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedIdealCoefficientAddSubgroup I v :=
  a + principalCrossedIdealCoefficientAddMap I v b

/-- **The actual original reconstruction law identifies the kernel-unit gauge.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided square-zero ideal
\(I\), \(v:G\to R^\times\), \(b\in I\), and \(a\in Z_v\).
Let \(L_v(a)(x)=(1+a(x))v(x)\) be the original reconstructed lift.
Then
\[\Gamma_b(L_v(a))=L_v(a+d_vb).\]
The equality is derived from actual ideal products and original unit inverse values;
it is not a hypothesis defining the gauge action.

Source: derived here.
-/
theorem originalUnitGroupKernelGauge_reconstruction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (b : I) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalUnitGroupKernelGauge I hI b
        (actualCrossedCoefficientUnitLift I hI v a.val a.property.1 a.property.2) =
      actualCrossedCoefficientUnitLift I hI v
        (originalCrossedIdealGaugeTranslation I v b a).val
        (originalCrossedIdealGaugeTranslation I v b a).property.1
        (originalCrossedIdealGaugeTranslation I v b a).property.2 := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  have hba : b.val * (a.val x).val = 0 := hI b.val b.property (a.val x).val (a.val x).property
  have hvb : (v x).val * b.val ∈ I := I.mul_mem_left (v x).val b.property
  have havb : (a.val x).val * ((v x).val * b.val) = 0 :=
    hI (a.val x).val (a.val x).property _ hvb
  have hbvb : b.val * ((v x).val * b.val) = 0 := hI b.val b.property _ hvb
  have hc : (((v x).val * b.val) * (v x).inv) * (v x).val = (v x).val * b.val := by
    rw [mul_assoc ((v x).val * b.val) (v x).inv (v x).val, (v x).inv_val, mul_one]
  change ((1 + b.val) * ((1 + (a.val x).val) * (v x).val)) * (1 - b.val) =
    (1 + ((a.val x).val + (b.val - ((v x).val * b.val) * (v x).inv))) * (v x).val
  calc
    ((1 + b.val) * ((1 + (a.val x).val) * (v x).val)) * (1 - b.val) =
        (v x).val + (a.val x).val * (v x).val + b.val * (v x).val - (v x).val * b.val +
          (b.val * (a.val x).val) * (v x).val -
          (a.val x).val * ((v x).val * b.val) - b.val * ((v x).val * b.val) -
          (b.val * (a.val x).val) * ((v x).val * b.val) := by noncomm_ring
    _ = (v x).val + (a.val x).val * (v x).val + b.val * (v x).val - (v x).val * b.val := by
      simp only [hba, havb, hbvb, zero_mul, add_zero, sub_zero]
    _ = (1 + ((a.val x).val + (b.val - ((v x).val * b.val) * (v x).inv))) * (v x).val := by
      calc
        _ = (v x).val + (a.val x).val * (v x).val + b.val * (v x).val -
            (((v x).val * b.val) * (v x).inv) * (v x).val := by rw [hc]
        _ = _ := by noncomm_ring

/-- **The original reconstructed crossed coefficients recover every original lift.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
Then
\[L_v(a_m)=m.\]
This group-homomorphism equality follows from the existing pointwise recovery law.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_reconstruction (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) :
    actualCrossedCoefficientUnitLift I hI v (actualUnitLiftIdealCoefficient I hI m v hm)
        (actualUnitLiftIdealCoefficient_one I hI m v hm)
        (actualUnitLiftIdealCoefficient_crossed I hI m v hm) = m := by
  apply MonoidHom.ext
  intro x
  exact actualUnitLiftIdealCoefficient_recovers I hI m v hm x

/-- **The original kernel-unit gauge has the actual principal coefficient difference.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.

Source: derived here.
-/
theorem actualUnitLiftIdealCoefficient_kernelGauge (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (b : I) (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) (x : G) :
    actualUnitLiftIdealCoefficient I hI (originalUnitGroupKernelGauge I hI b m) v
        (originalUnitGroupKernelGauge_reduction I hI b m v hm) x =
      actualUnitLiftIdealCoefficient I hI m v hm x +
        (principalCrossedIdealCoefficientAddMap I v b).val x := by
  let a : originalCrossedIdealCoefficientAddSubgroup I v :=
    ⟨actualUnitLiftIdealCoefficient I hI m v hm,
      actualUnitLiftIdealCoefficient_one I hI m v hm,
      actualUnitLiftIdealCoefficient_crossed I hI m v hm⟩
  have hr : actualCrossedCoefficientUnitLift I hI v a.val a.property.1 a.property.2 = m :=
    actualUnitLiftIdealCoefficient_reconstruction I hI m v hm
  have hg := originalUnitGroupKernelGauge_reconstruction I hI v b a
  rw [hr] at hg
  have hc := actualCrossedCoefficientUnitLift_coefficients I hI v
    (originalCrossedIdealGaugeTranslation I v b a).val
    (originalCrossedIdealGaugeTranslation I v b a).property.1
    (originalCrossedIdealGaugeTranslation I v b a).property.2 x
  rw [← hg] at hc
  exact hc

end MathlibExt.UnitGroupLiftReconstruction
