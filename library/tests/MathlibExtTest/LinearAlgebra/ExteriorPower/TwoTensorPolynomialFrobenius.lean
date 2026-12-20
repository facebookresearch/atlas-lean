/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCharacteristicTwoDiagonal
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.ZMod.Basic
public import Lean.Elab.Tactic.Omega

/-!
# A polynomial diagonal class requires the module span of Frobenius image

Over `F₂[X]`, the class `X·[1⊗1]` lies in the diagonal-generated kernel of
the symmetric wedge map and is nonzero. It is not itself the diagonal of
any polynomial: multiplication reads a diagonal as a square, whereas `X`
has odd degree. This distinguishes the module span of diagonal classes
from their actual semilinear image and detects failure of ordinary
linearity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.TwoTensorPolynomialFrobenius

open exteriorPower Polynomial
open scoped TensorProduct

local notation "P" => Polynomial (ZMod 2)
local notation "Sym" => (P ⊗[P] P) ⧸ LinearMap.range (twoTensorUnshuffle P P)

/-- Multiplication is the symmetric bilinear readout of a polynomial tensor class.

\(m([x\otimes y])=xy\).

Source: derived here. -/
def multiplicationReadout : Sym →ₗ[P] P :=
  twoTensorSymmetricLift P P (LinearMap.mul P P) (fun x y => mul_comm x y)

private theorem multiplicationReadout_diagonal (x : P) :
    multiplicationReadout (twoTensorSymmetricDiagonal P P x) = x * x := rfl

/-- The polynomial kernel point is `X` times the diagonal class of one.

\(c=X\,[1\otimes1]\in\operatorname{Sym}^2(\mathbf F_2[X])\).

Source: derived here. -/
def polynomialDiagonalClass : Sym :=
  (Polynomial.X : P) • twoTensorSymmetricDiagonal P P 1

/-- Multiplication reads the polynomial diagonal class as `X`.

\(m(c)=X\).

Source: derived here. -/
theorem multiplicationReadout_class : multiplicationReadout polynomialDiagonalClass = X := by
  rw [polynomialDiagonalClass, map_smul, multiplicationReadout_diagonal]
  simp only [one_mul, smul_eq_mul, mul_one]

/-- The polynomial diagonal class is nonzero.

\(c\ne0\).

Source: derived here. -/
theorem polynomialDiagonalClass_ne_zero : polynomialDiagonalClass ≠ 0 := by
  intro h
  have hm := congrArg multiplicationReadout h
  rw [multiplicationReadout_class, map_zero] at hm
  exact Polynomial.X_ne_zero hm

/-- The class lies in the module span of all Frobenius-diagonal values.

\(c\in\operatorname{span}_P(d_P(P))\).

Source: derived here. -/
theorem polynomialDiagonalClass_mem_span :
    polynomialDiagonalClass ∈ Submodule.span P (Set.range (twoTensorSymmetricDiagonal P P)) := by
  exact (Submodule.span P (Set.range (twoTensorSymmetricDiagonal P P))).smul_mem X
    (Submodule.subset_span ⟨1, rfl⟩)

/-- The nonzero class belongs to the kernel of the symmetric wedge map.

\(\mu_{\mathrm{sym}}(c)=0\).

Source: derived here. -/
theorem symmetricWedgeDesc_polynomialClass :
    twoTensorSymmetricWedgeDesc P P polynomialDiagonalClass = 0 := by
  exact (symmetricWedgeDesc_eq_zero_iff_span_diagonal P P _).mpr
    polynomialDiagonalClass_mem_span

private theorem square_ne_X (y : P) : y ^ 2 ≠ X := by
  intro h
  by_cases hy : y = 0
  · exact Polynomial.X_ne_zero (by simpa only [hy, zero_pow (by decide)] using h.symm)
  · have hc : y.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hy
    have hd := Polynomial.natDegree_pow' (p := y) (n := 2) (pow_ne_zero 2 hc)
    rw [h, Polynomial.natDegree_X] at hd
    omega

/-- `X` is not in the actual Frobenius image of the polynomial ring.

\(X\notin\operatorname{im}(y\mapsto y^2)\).

Source: derived here. -/
theorem X_not_mem_frobenius_range :
    (Polynomial.X : P) ∉ Set.range (frobenius P 2) := by
  rintro ⟨y, hy⟩
  exact square_ne_X y (by simpa only [frobenius_def] using hy)

/-- The polynomial class is not a single Frobenius-diagonal value.

\(c\notin d_P(P)\).

Source: derived here. -/
theorem polynomialDiagonalClass_not_mem_diagonal_range :
    polynomialDiagonalClass ∉ Set.range (twoTensorSymmetricDiagonal P P) := by
  rintro ⟨y, hy⟩
  have h := congrArg multiplicationReadout hy
  rw [multiplicationReadout_diagonal, multiplicationReadout_class] at h
  exact square_ne_X y (by simpa only [pow_two] using h)

/-- The module span of diagonal values is strictly larger than their actual image here.

\(\operatorname{span}_P(d_P(P))\ne d_P(P)\).

Source: derived here. -/
theorem diagonal_span_ne_range :
    (Submodule.span P (Set.range (twoTensorSymmetricDiagonal P P)) : Set Sym) ≠
      Set.range (twoTensorSymmetricDiagonal P P) := by
  intro h
  apply polynomialDiagonalClass_not_mem_diagonal_range
  rw [← h]
  exact polynomialDiagonalClass_mem_span

/-- The diagonal map does not satisfy ordinary polynomial-linearity at `X` and one.

\(d_P(X\cdot1)\ne X\,d_P(1)\).

Source: derived here. -/
theorem diagonal_not_ordinary_linear_at_X :
    twoTensorSymmetricDiagonal P P ((Polynomial.X : P) • (1 : P)) ≠
      (Polynomial.X : P) • twoTensorSymmetricDiagonal P P 1 := by
  intro h
  apply polynomialDiagonalClass_not_mem_diagonal_range
  exact ⟨X • (1 : P), h⟩

end MathlibExtTest.TwoTensorPolynomialFrobenius
