/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.WedgePolynomialHomologyReadout
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Nonflat coefficients kill a detected polynomial connecting map

Tensoring with `S=R/(X)` kills the nonzero readout of the wedge
boundary. This calculates the tensor image of the connecting-map
composition without a preservation-of-exactness premise.
The same coefficient functor sends the monic map `X:R→R` to zero on a
proved nonzero tensor, giving a separate monicity-loss witness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.WedgePolynomialTensorCoefficient

open CategoryTheory Limits MonoidalCategory
open WedgePolynomialXYQuotient WedgePolynomialXYComplex WedgePolynomialHomologyReadout
open scoped TensorProduct

/-- The coefficient functor is left tensoring by the quotient module.

\(F=S\otimes_R(-),\quad S=R/(X)\).

Source: derived here. -/
def coefficientFunctor : ModuleCat XYRing ⥤ ModuleCat XYRing :=
  tensorLeft (ModuleCat.of XYRing XCoefficients)

private theorem x_smul_coefficient (s : XCoefficients) : x • s = 0 := by
  rw [Algebra.smul_def]
  have hx : algebraMap XYRing XCoefficients x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [hx, zero_mul]

/-- Every coefficient element kills the mixed quotient class when tensoring.

\(s\otimes[XY]=0\quad(s\in S)\).

Source: derived here. -/
theorem coefficient_tmul_mixed_class (s : XCoefficients) :
    s ⊗ₜ[XYRing] (squareIdeal : Submodule XYRing XYRing).mkQ (x * y) = 0 := by
  have h : (squareIdeal : Submodule XYRing XYRing).mkQ (x * y) =
      x • (squareIdeal : Submodule XYRing XYRing).mkQ y := by
    change (squareIdeal : Submodule XYRing XYRing).mkQ (x • y) = _
    rw [map_smul]
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    x_smul_coefficient, TensorProduct.zero_tmul]

/-- The tensor image of the detected boundary homomorphism is zero.

\(F(\rho_H\circ[XYd_{00}])=0\).

Source: derived here. -/
theorem coefficient_detected_boundary_eq_zero :
    coefficientFunctor.map (boundaryClass ≫ homologyReadout) = 0 := by
  rw [boundaryClass_readout]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro s r
    change s ⊗ₜ[XYRing] (r • (squareIdeal : Submodule XYRing XYRing).mkQ (x * y)) = 0
    rw [TensorProduct.tmul_smul, coefficient_tmul_mixed_class, smul_zero]
  · intro u v hu hv
    simp only [map_add, hu, hv, add_zero]

/-- The tensor image of the connecting-map evaluation and readout vanishes.

\(F(\rho_H\circ\partial\circ[w])=0\).

Source: derived here. -/
theorem coefficient_connecting_readout_eq_zero :
    coefficientFunctor.map (exteriorClass ≫
      xySequenceShortExact.δ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) ≫
        homologyReadout) = 0 := by
  rw [← Category.assoc, boundary_on_word]
  exact coefficient_detected_boundary_eq_zero

/-- This connecting-map readout was nonzero before applying the coefficient functor.

\(\rho_H\circ\partial\circ[w]\ne0\).

Source: derived here. -/
theorem connecting_readout_ne_zero :
    exteriorClass ≫
      xySequenceShortExact.δ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) ≫
        homologyReadout ≠ 0 := by
  rw [← Category.assoc, boundary_on_word, boundaryClass_readout]
  intro h
  have h₀ := congrArg (fun f => f (1 : XYRing)) h
  change (1 : XYRing) • (squareIdeal : Submodule XYRing XYRing).mkQ (x * y) = 0 at h₀
  rw [one_smul] at h₀
  exact xy_class_ne_zero h₀

private def originEvaluation : XYRing →+* ZMod 2 :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom 0) 0

private theorem originEvaluation_x : originEvaluation x = 0 := by
  simp [originEvaluation, x]

private theorem span_x_le_origin_kernel :
    Ideal.span ({x} : Set XYRing) ≤ RingHom.ker originEvaluation := by
  apply Ideal.span_le.mpr
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst a
  exact originEvaluation_x

/-- The coefficient quotient has a nonzero unit, detected by evaluation at the origin.

\(1_S\ne0\).

Source: derived here. -/
theorem coefficient_one_ne_zero : (1 : XCoefficients) ≠ 0 := by
  intro h
  change Ideal.Quotient.mk (Ideal.span ({x} : Set XYRing)) (1 : XYRing) = 0 at h
  have hk := span_x_le_origin_kernel (Ideal.Quotient.eq_zero_iff_mem.mp h)
  change originEvaluation (1 : XYRing) = 0 at hk
  exact one_ne_zero (by simpa only [map_one] using hk)

/-- The first polynomial variable is nonzero.

\(X\ne0\text{ in }\mathbf F_2[X,Y]\).

Source: derived here. -/
theorem x_ne_zero : x ≠ 0 := by
  intro h
  have hc := congrArg (fun p : XYRing => p.coeff 0) h
  have hx : (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
    simpa only [x, Polynomial.coeff_C_zero, Polynomial.coeff_zero] using hc
  exact Polynomial.X_ne_zero hx

/-- Multiplication by the first variable is the scalar endomorphism of the ring module.

\(m_X(r)=Xr\).

Source: derived here. -/
def xMultiplication : XYRing →ₗ[XYRing] XYRing := x • LinearMap.id

/-- This endomorphism is injective over the polynomial domain.

\(m_X\text{ is injective}\).

Source: derived here. -/
theorem xMultiplication_injective : Function.Injective xMultiplication := by
  intro r s h
  change x * r = x * s at h
  have hz : x * (r - s) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp hz with hx | hrs
  · exact (x_ne_zero hx).elim
  · exact sub_eq_zero.mp hrs

/-- Its coefficient tensor map is the tensor of the identity and multiplication.

\(1_S\otimes m_X:S\otimes_R R\to S\otimes_R R\).

Source: derived here. -/
def coefficientXMap : XCoefficients ⊗[XYRing] XYRing →ₗ[XYRing]
    XCoefficients ⊗[XYRing] XYRing := TensorProduct.map LinearMap.id xMultiplication

/-- The coefficient tensor map is zero because `X` annihilates the coefficient module.

\(1_S\otimes m_X=0\).

Source: derived here. -/
theorem coefficientXMap_eq_zero : coefficientXMap = 0 := by
  apply LinearMap.ext
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro s r
    change s ⊗ₜ[XYRing] (x • r) = 0
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', x_smul_coefficient,
      TensorProduct.zero_tmul]
  · intro u v hu hv
    simp only [map_add, hu, hv, add_zero]

/-- The scalar unit tensor is nonzero by the right unitor.

\(1_S\otimes1_R\ne0\).

Source: derived here. -/
theorem coefficient_unit_tensor_ne_zero :
    (1 : XCoefficients) ⊗ₜ[XYRing] (1 : XYRing) ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid XYRing XCoefficients) h
  exact coefficient_one_ne_zero (by simpa using hv)

/-- The coefficient tensor map is not injective despite the original map being injective.

\(1_S\otimes m_X\text{ is not injective}\).

Source: derived here. -/
theorem coefficientXMap_not_injective : ¬Function.Injective coefficientXMap := by
  intro h
  apply coefficient_unit_tensor_ne_zero
  apply h
  rw [coefficientXMap_eq_zero]
  rfl

/-- The original ring endomorphism is monic in the module category.

\(m_X:R\to R\text{ is monic}\).

Source: derived here. -/
theorem xMultiplication_mono : Mono (ModuleCat.ofHom xMultiplication) :=
  (ModuleCat.mono_iff_injective _).mpr xMultiplication_injective

/-- The coefficient functor loses this monicity.

\(F(m_X)\text{ is not monic}\).

Source: derived here. -/
theorem coefficient_xMultiplication_not_mono :
    ¬Mono (coefficientFunctor.map (ModuleCat.ofHom xMultiplication)) := by
  rw [ModuleCat.mono_iff_injective]
  exact coefficientXMap_not_injective

end MathlibExtTest.WedgePolynomialTensorCoefficient
