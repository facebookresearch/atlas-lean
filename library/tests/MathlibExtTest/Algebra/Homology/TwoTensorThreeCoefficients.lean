/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorInvertTwoSplitting
public import Mathlib.Data.ZMod.Basic

/-!
# Two-splitting with coefficients of characteristic three

Two is its own inverse in `ZMod 3`. For any additive coefficient functor
from integer modules, the two maps of the wedge-kernel splitting are
therefore twice the mapped symmetrizer and unshuffle. The mapped complex
is short exact and its native homology vanishes, without an exactness
assumption on that coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM vS

namespace MathlibExtTest.TwoTensorThreeCoefficients

open CategoryTheory exteriorPower

variable (M : Type uM) [AddCommGroup M] [Module ℤ M]
  (F : ModuleCat.{uM} ℤ ⥤ ModuleCat.{vS} (ZMod 3)) [F.Additive]

/-- Two is a self-inverse coefficient unit in characteristic three.

\(u=2\in\mathbf F_3^\times,\quad u^{-1}=2\).

Source: derived here. -/
def coefficientTwoUnit : (ZMod 3)ˣ where
  val := 2
  inv := 2
  val_inv := by decide
  inv_val := by decide

/-- The splitting retraction is twice the mapped symmetrizer.

\(r=2F(\sigma_M)\quad(S=\mathbf F_3)\).

Source: derived here. -/
theorem coefficientSplitting_r :
    (twoTensorCoefficientSplitting ℤ M (ZMod 3) F coefficientTwoUnit rfl).r =
      (2 : ZMod 3) • (twoTensorKernelHomotopy_map ℤ M F).h₁ := rfl

/-- The splitting section is twice the mapped signed unshuffle.

\(s=2F(\delta_M)\quad(S=\mathbf F_3)\).

Source: derived here. -/
theorem coefficientSplitting_s :
    (twoTensorCoefficientSplitting ℤ M (ZMod 3) F coefficientTwoUnit rfl).s =
      (2 : ZMod 3) • (twoTensorKernelHomotopy_map ℤ M F).h₂ := rfl

/-- Every such additive characteristic-three coefficient image is short exact.

\(F(K_M)\text{ is short exact}\quad(S=\mathbf F_3)\).

Source: derived here. -/
theorem coefficientComplex_shortExact : ((twoTensorKernelComplex ℤ M).map F).ShortExact where
  exact := (twoTensorCoefficientSplitting ℤ M (ZMod 3) F coefficientTwoUnit rfl).exact
  mono_f := (twoTensorCoefficientSplitting ℤ M (ZMod 3) F coefficientTwoUnit rfl).mono_f
  epi_g := (twoTensorCoefficientSplitting ℤ M (ZMod 3) F coefficientTwoUnit rfl).epi_g

/-- Its native middle homology has only the zero element.

\(h=0\quad(h\in H(F(K_M)),\ S=\mathbf F_3)\).

Source: derived here. -/
theorem coefficientHomology_eq_zero
    [((twoTensorKernelComplex ℤ M).map F).HasHomology]
    (x : ((twoTensorKernelComplex ℤ M).map F).homology) : x = 0 :=
  mappedKernel_homology_eq_zero_of_unit_two ℤ M (ZMod 3) F coefficientTwoUnit rfl x

end MathlibExtTest.TwoTensorThreeCoefficients
