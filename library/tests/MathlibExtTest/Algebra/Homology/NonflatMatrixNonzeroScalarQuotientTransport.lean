/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarInvisibleIdealMiddleDetection
public import MathlibExtTest.Algebra.Homology.NoncommMatrixBoundaryInvisibleUnit
public import MathlibExtTest.Algebra.Homology.RegularMatrixNonflatIntegerTensor

/-!
# A nonzero matrix boundary class survives restriction to the original nonflat integral module

Scalar two is detected on the original native kernel element E12.
Its invisible-quotient class is nonzero and remains nonzero after
actual integer restriction, beside the original tensor monicity failure.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatMatrixScalarQuotient

open CategoryTheory CategoryTheory.Limits MathlibExt.ScalarBoundaryObservation
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "D" => firstLoopActionDefectFamily (R := S) g (fun m => mul_comm _ _)
local notation "d" => firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X
local notation "V" => (H.obj X).V

/-- **The original scalar-two matrix coefficient is a native action endomorphism.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

Let \(t=2\in\mathrm{End}(X)\), on the original two-action matrix module.
Its underlying value is twice each original matrix, and both monoid actions are retained.

Source: derived here.
-/
def twoCoefficient : End X := 2

/-- **The original scalar-two action endomorphism retains its native coefficient values.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

For \(q\in S\), the actual underlying map satisfies \(t(q)=q+q\),
with its original noncommutative matrix carrier and scalar action unchanged.

Source: derived here.
-/
theorem twoCoefficient_value (q : S) : twoCoefficient.asHom.hom q = q + q := by
  change (2 : ℕ) • q = q + q
  exact two_nsmul q

/-- **The original scalar-two coefficient is visible at the native matrix boundary.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

On the original native kernel element \(k_e\), inclusion has value \(e=E_{12}\).
Its scalar-two value is \(2e=p\ne0\), so the actual \(t\notin I_D\).

Source: derived here.
-/
theorem twoCoefficient_not_invisible : twoCoefficient ∉ boundaryInvisibleIdeal D X := by
  intro h
  have hk := (mem_boundaryInvisibleIdeal_iff D X twoCoefficient).mp h
  have hzero := congrArg End.asHom hk.1
  change (kernelBoundaryEnd D X twoCoefficient).asHom = End.addEquiv (X := kernel d) 0 at hzero
  have hz : (kernelBoundaryEnd D X twoCoefficient).asHom = 0 := by
    simpa only [map_zero] using hzero
  have hi := kernelBoundaryEnd_ι D X twoCoefficient
  rw [hz, zero_comp] at hi
  have hv := congrArg (fun f : kernel d ⟶ X => f.hom kernelE) hi
  change (0 : S) = twoCoefficient.asHom.hom ((kernel.ι d).hom kernelE) at hv
  rw [kernelE_value, twoCoefficient_value] at hv
  exact p_values.1 (by simpa only [p, two_mul] using hv.symm)

/-- **The original scalar-two invisible-quotient class is nonzero.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

The actual original class \([t]\in\mathrm{End}(X)/I_D\) is nonzero,
by the native ideal quotient and the proved original boundary detection.

Source: derived here.
-/
theorem twoCoefficient_class_nonzero :
    Ideal.Quotient.mk (boundaryInvisibleIdeal D X) twoCoefficient ≠ 0 := by
  intro h
  exact twoCoefficient_not_invisible (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- **The original boundary quotient has a nonzero actual unit class.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

If \(1\in I_D\), left ideal absorption would give \(t\in I_D\).
Hence \([1]\ne0\), on the original two-action endomorphism ring.

Source: derived here.
-/
theorem original_one_class_nonzero : Ideal.Quotient.mk (boundaryInvisibleIdeal D X) 1 ≠ 0 := by
  intro h
  have h1 := Ideal.Quotient.eq_zero_iff_mem.mp h
  have ht := (boundaryInvisibleIdeal D X).mul_mem_left twoCoefficient h1
  exact twoCoefficient_not_invisible (by simpa only [mul_one] using ht)

/-- **Actual integer restriction retains the original nonzero scalar-two quotient class.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

The native injective quotient transport sends the actual original
\([t]\ne0\) to a nonzero class over integers, on the original restricted action module.

Source: derived here.
-/
theorem restricted_two_class_nonzero :
    scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X
      (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) twoCoefficient) ≠ 0 := by
  intro h
  exact twoCoefficient_class_nonzero
    ((scalarBoundaryQuotientRingMap_zero_iff φ g (fun m => mul_comm _ _) X _).mp h)

/-- **The actual nonzero quotient transport coexists with genuine original nonflat tensor failure.**
Use the original noncommutative \(S=M_2(\mathbb Z/4)\), its two-action
module \(X\), selected defect \(d=E_{12}\), and actual integer restriction \(H\).
All native kernel elements, quotient classes and original nonflat tensor controls are retained.

On the original integral \(V=(H(X)).V\), tensoring the injective integer
scalar-four map is not injective. The original scalar-two boundary quotient class nevertheless
survives actual faithful restriction to this same integral module.

Source: derived here.
-/
theorem genuine_nonflat_nonzero_quotient_transport :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      scalarBoundaryQuotientRingMap φ g (fun m => mul_comm _ _) X
        (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) twoCoefficient) ≠ 0 :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, restricted_two_class_nonzero⟩

end MathlibExtTest.NonflatMatrixScalarQuotient
