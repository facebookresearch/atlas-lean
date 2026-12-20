/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectSequence

/-!
# Coefficient invertibility from scalar annihilators

If n kills an object, a Bezout equation u*m+v*n=1 gives an explicit inverse for
multiplication by m on that object. The native kernel and cokernel of n·id are
both killed by n, so this criterion applies to their original coefficient
operators. Invertibility is derived from annihilation and the arithmetic
identity, rather than supplied as a comparison or original coefficient-unit premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C) (n m u v : ℤ)

/-- A scalar annihilator and a Bezout equation force the inverse scalar composition. -/
theorem scalarAnnihilatorBezout_identity (hn : n • 𝟙 M = 0) (hbez : u * m + v * n = 1) :
    (u * m) • 𝟙 M = 𝟙 M := by
  have h := congrArg (fun a : ℤ => a • 𝟙 M) hbez
  simpa only [add_zsmul, mul_smul, hn, smul_zero, add_zero, one_zsmul] using h

/-- The explicit inverse coefficient follows from the original scalar annihilator. -/
def scalarAnnihilatorBezoutIso (hn : n • 𝟙 M = 0) (hbez : u * m + v * n = 1) : M ≅ M where
  hom := m • 𝟙 M
  inv := u • 𝟙 M
  hom_inv_id := by
    rw [scalarProduct_comp, mul_comm m u]
    exact scalarAnnihilatorBezout_identity M n m u v hn hbez
  inv_hom_id := by
    rw [scalarProduct_comp]
    exact scalarAnnihilatorBezout_identity M n m u v hn hbez

/-- The Bezout isomorphism's forward map is the original coefficient operator. -/
@[simp] theorem scalarAnnihilatorBezoutIso_hom
    (hn : n • 𝟙 M = 0) (hbez : u * m + v * n = 1) :
    (scalarAnnihilatorBezoutIso M n m u v hn hbez).hom = m • 𝟙 M := rfl

/-- The Bezout isomorphism's inverse is the computed original integer coefficient. -/
@[simp] theorem scalarAnnihilatorBezoutIso_inv
    (hn : n • 𝟙 M = 0) (hbez : u * m + v * n = 1) :
    (scalarAnnihilatorBezoutIso M n m u v hn hbez).inv = u • 𝟙 M := rfl

/-- The original coefficient acts invertibly from annihilation and a primitive Bezout equation. -/
theorem scalarAnnihilatorBezout_isIso
    (hn : n • 𝟙 M = 0) (hbez : u * m + v * n = 1) : IsIso (m • 𝟙 M) :=
  (scalarAnnihilatorBezoutIso M n m u v hn hbez).isIso_hom

/-- The native n-torsion object is actually annihilated by the original scalar n. -/
theorem scalarKernel_annihilator : n • 𝟙 (kernel (n • 𝟙 M)) = 0 := by
  apply (cancel_mono (kernel.ι (n • 𝟙 M))).1
  simpa only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, Limits.zero_comp] using
      kernel.condition (n • 𝟙 M)

/-- The native n-coinvariant object is actually annihilated by the original scalar n. -/
theorem scalarCokernel_annihilator : n • 𝟙 (cokernel (n • 𝟙 M)) = 0 := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simpa only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, Limits.comp_zero] using
      cokernel.condition (n • 𝟙 M)

/-- A primitive Bezout equation gives an explicit inverse coefficient on scalar torsion. -/
def scalarKernelBezoutIso (hbez : u * m + v * n = 1) :
    kernel (n • 𝟙 M) ≅ kernel (n • 𝟙 M) :=
  scalarAnnihilatorBezoutIso (kernel (n • 𝟙 M)) n m u v
    (scalarKernel_annihilator M n) hbez

/-- A primitive Bezout equation gives an explicit inverse coefficient on scalar coinvariants. -/
def scalarCokernelBezoutIso (hbez : u * m + v * n = 1) :
    cokernel (n • 𝟙 M) ≅ cokernel (n • 𝟙 M) :=
  scalarAnnihilatorBezoutIso (cokernel (n • 𝟙 M)) n m u v
    (scalarCokernel_annihilator M n) hbez

/-- The computed torsion inverse acts on the original native kernel, with no chart outcome input. -/
theorem scalarKernelBezout_isIso (hbez : u * m + v * n = 1) :
    IsIso (m • 𝟙 (kernel (n • 𝟙 M))) :=
  (scalarKernelBezoutIso M n m u v hbez).isIso_hom

/-- The computed quotient inverse acts on the original native cokernel,
with no unit outcome input. -/
theorem scalarCokernelBezout_isIso (hbez : u * m + v * n = 1) :
    IsIso (m • 𝟙 (cokernel (n • 𝟙 M))) :=
  (scalarCokernelBezoutIso M n m u v hbez).isIso_hom

/-- The two explicit computed kernel coefficients compose to the original identity. -/
theorem scalarKernelBezout_hom_inv (hbez : u * m + v * n = 1) :
    (m • 𝟙 (kernel (n • 𝟙 M))) ≫ (u • 𝟙 (kernel (n • 𝟙 M))) = 𝟙 _ :=
  (scalarKernelBezoutIso M n m u v hbez).hom_inv_id

/-- The two explicit computed quotient coefficients compose to the original identity. -/
theorem scalarCokernelBezout_hom_inv (hbez : u * m + v * n = 1) :
    (m • 𝟙 (cokernel (n • 𝟙 M))) ≫ (u • 𝟙 (cokernel (n • 𝟙 M))) = 𝟙 _ :=
  (scalarCokernelBezoutIso M n m u v hbez).hom_inv_id

end CategoryTheory.ShortComplex
