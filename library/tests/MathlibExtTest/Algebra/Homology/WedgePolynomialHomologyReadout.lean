/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.WedgePolynomialXYComplex

/-!
# Detecting the polynomial wedge boundary in homology

The first tensor coordinate of a wedge-kernel differential belongs to
`(X²,Y²)`. It therefore gives an opcycle and homology readout to
`R/(X²,Y²)`. The diagonal boundary representative is read as the nonzero
class `XY`. This proves that the connecting map is nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.WedgePolynomialHomologyReadout

open CategoryTheory Limits exteriorPower
open WedgePolynomialXYQuotient WedgeRankOneTensorDifferential WedgePolynomialXYComplex
open scoped TensorProduct

/-- The readout takes values in the quotient by the two square monomials.

\(Q=R/(X^2,Y^2)\).

Source: derived here. -/
abbrev SquareClasses := XYRing ⧸ (squareIdeal : Submodule XYRing XYRing)

/-- The wedge-kernel readout is its first tensor coordinate modulo the square ideal.

\(\rho(d)=[C_{00}(d)]\).

Source: derived here. -/
def kernelReadout : LinearMap.ker (twoTensorWedge XYRing XYModule) →ₗ[XYRing] SquareClasses :=
  (squareIdeal : Submodule XYRing XYRing).mkQ.comp
    ((tensor00 XYRing).comp (LinearMap.ker (twoTensorWedge XYRing XYModule)).subtype)

/-- The kernel differential is annihilated by the readout.

\(\rho(K(A_{X,Y})d)=0\).

Source: derived here. -/
theorem kernelReadout_differential (d : LinearMap.ker (twoTensorWedge XYRing XYModule)) :
    kernelReadout (twoTensorWedgeKernelMap XYRing (rankOneMap XYRing x y) d) = 0 := by
  have h2 : (2 : XYRing) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by norm_num
    have hi := congrArg (Polynomial.C : ZMod 2 → Polynomial (ZMod 2)) hz
    have ho := congrArg (Polynomial.C : Polynomial (ZMod 2) → XYRing) hi
    simpa only [map_natCast, map_zero] using ho
  change (squareIdeal : Submodule XYRing XYRing).mkQ
    (tensor00 XYRing (twoTensorWedgeKernelMap XYRing (rankOneMap XYRing x y) d :
      XYModule ⊗[XYRing] XYModule)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  rw [kernel_rankOneMap_tensor00 XYRing h2]
  apply squareIdeal.add_mem
  · rw [mul_comm]
    exact squareIdeal.smul_mem (tensor00 XYRing d) (Ideal.subset_span (by simp))
  · rw [mul_comm]
    exact squareIdeal.smul_mem (tensor11 XYRing d) (Ideal.subset_span (by simp))

/-- The diagonal point is read as one in the square quotient.

\(\rho(d_{00})=[1]\).

Source: derived here. -/
theorem kernelReadout_diagonalPoint :
    kernelReadout diagonalPoint = (squareIdeal : Submodule XYRing XYRing).mkQ 1 := by
  change (squareIdeal : Submodule XYRing XYRing).mkQ
    (tensor00 XYRing (e₀ ⊗ₜ[XYRing] e₀)) = _
  simp only [tensor00, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearMap.fst_apply, e₀, smul_eq_mul, mul_one]

/-- The polynomial boundary representative is read as the mixed quotient class.

\(\rho(XYd_{00})=[XY]\).

Source: derived here. -/
theorem kernelReadout_mixed_diagonal :
    kernelReadout ((x * y) • diagonalPoint) =
      (squareIdeal : Submodule XYRing XYRing).mkQ (x * y) := by
  rw [map_smul, kernelReadout_diagonalPoint]
  change (x * y) • (squareIdeal : Submodule XYRing XYRing).mkQ 1 = _
  rw [← map_smul]
  simp only [smul_eq_mul, mul_one]

/-- The degree-zero readout is the same linear map on the lifted kernel module.

\(r_0:D(K)_0\to Q\).

Source: derived here. -/
def readout : xySequence.X₁.X 0 ⟶ ModuleCat.of XYRing SquareClasses :=
  ModuleCat.ofHom (kernelReadout.comp ULift.moduleEquiv.toLinearMap)

private theorem readout_differential : xySequence.X₁.d 1 0 ≫ readout = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro d
  change kernelReadout (twoTensorWedgeKernelMap XYRing (rankOneMap XYRing x y) d.down) = 0
  exact kernelReadout_differential d.down

/-- The readout descends through the degree-zero opcycle quotient.

\(\bar\rho:\operatorname{opcycles}_0(D(K))\to Q\).

Source: derived here. -/
def opcycleReadout : xySequence.X₁.opcycles 0 ⟶ ModuleCat.of XYRing SquareClasses :=
  xySequence.X₁.descOpcycles readout 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    (by exact readout_differential)

/-- Restricting the opcycle readout gives a homology morphism.

\(\rho_H:H_0(D(K))\to Q\).

Source: derived here. -/
def homologyReadout : xySequence.X₁.homology 0 ⟶ ModuleCat.of XYRing SquareClasses :=
  xySequence.X₁.homologyι 0 ≫ opcycleReadout

/-- The boundary class is detected as the scalar point with value `[XY]`.

\(\rho_H([XYd_{00}])(r)=r[XY]\).

Source: derived here. -/
theorem boundaryClass_readout :
    boundaryClass ≫ homologyReadout =
      ModuleCat.ofHom (LinearMap.toSpanSingleton XYRing SquareClasses
        ((squareIdeal : Submodule XYRing XYRing).mkQ (x * y))) := by
  simp only [boundaryClass, homologyReadout, opcycleReadout, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_descOpcycles]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change kernelReadout (r • ((x * y) • diagonalPoint)) =
    r • (squareIdeal : Submodule XYRing XYRing).mkQ (x * y)
  rw [map_smul, kernelReadout_mixed_diagonal]

/-- The detected boundary homology class map is nonzero.

\([XYd_{00}]:R\to H_0(D(K))\ne0\).

Source: derived here. -/
theorem boundaryClass_ne_zero : boundaryClass ≠ 0 := by
  intro h
  have hr := boundaryClass_readout
  rw [h, zero_comp] at hr
  have h₀ := congrArg (fun f => f (1 : XYRing)) hr
  change (0 : SquareClasses) =
    (1 : XYRing) • (squareIdeal : Submodule XYRing XYRing).mkQ (x * y) at h₀
  rw [one_smul] at h₀
  exact xy_class_ne_zero h₀.symm

/-- The exterior cycle class is nonzero because its boundary is nonzero.

\([w]\ne0\text{ in }H_1(\Lambda^2(K))\).

Source: derived here. -/
theorem exteriorClass_ne_zero : exteriorClass ≠ 0 := by
  intro h
  have hc := boundary_on_word
  rw [h, zero_comp] at hc
  exact boundaryClass_ne_zero hc.symm

/-- The connecting morphism itself is nonzero.

\(\partial:H_1(\Lambda^2(K))\to H_0(D(K)),\quad\partial\ne0\).

Source: derived here. -/
theorem polynomial_boundary_ne_zero :
    xySequenceShortExact.δ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) ≠ 0 := by
  intro h
  have hc := boundary_on_word
  rw [h, comp_zero] at hc
  exact boundaryClass_ne_zero hc.symm

end MathlibExtTest.WedgePolynomialHomologyReadout
