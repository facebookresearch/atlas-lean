/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelHomotopy

/-!
# Additive transport of the canonical exterior two-homotopy

Every additive coefficient functor transports symmetrization and signed
unshuffle to a native short-complex homotopy from twice identity to zero.
Consequently multiplication by two on the mapped homology is zero. The
coefficient functor is not required to preserve kernels or homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uC vC

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  (F : ModuleCat.{max uR uM} R ⥤ C) [F.Additive]

/-- An additive coefficient functor transports the two-homotopy in the native model.

\(2,1_{F(K_M)}\simeq0\).

Source: derived here. -/
def twoTensorKernelHomotopy_map :
    ShortComplex.Homotopy ((2 : ℕ) • (𝟙 ((twoTensorKernelComplex R M).map F))) 0 where
  h₀ := 0
  h₁ := F.map (twoTensorKernelHomotopy R M).h₁
  h₂ := F.map (twoTensorKernelHomotopy R M).h₂
  h₃ := 0
  h₀_f := by simp
  g_h₃ := by simp
  comm₁ := by
    simp only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
      ShortComplex.zero_τ₁, add_zero]
    change (𝟙 (F.obj (twoTensorKernelComplex R M).X₁) +
        𝟙 (F.obj (twoTensorKernelComplex R M).X₁)) =
      F.map (twoTensorKernelComplex R M).f ≫
        F.map (twoTensorKernelHomotopy R M).h₁
    have h := (twoTensorKernelHomotopy R M).comm₁
    simp only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
      ShortComplex.zero_τ₁, add_zero] at h
    have e := congrArg F.map h
    simpa only [F.map_add, F.map_id, F.map_comp, add_zero] using e
  comm₂ := by
    simp only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
      ShortComplex.zero_τ₂, add_zero]
    change (𝟙 (F.obj (twoTensorKernelComplex R M).X₂) +
        𝟙 (F.obj (twoTensorKernelComplex R M).X₂)) =
      F.map (twoTensorKernelComplex R M).g ≫ F.map (twoTensorKernelHomotopy R M).h₂ +
        F.map (twoTensorKernelHomotopy R M).h₁ ≫ F.map (twoTensorKernelComplex R M).f
    have h := (twoTensorKernelHomotopy R M).comm₂
    simp only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
      ShortComplex.zero_τ₂, add_zero] at h
    have e := congrArg F.map h
    simpa only [F.map_add, F.map_id, F.map_comp, add_zero] using e
  comm₃ := by
    simp only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
      ShortComplex.zero_τ₃, zero_add, add_zero]
    change (𝟙 (F.obj (twoTensorKernelComplex R M).X₃) +
        𝟙 (F.obj (twoTensorKernelComplex R M).X₃)) =
      F.map (twoTensorKernelHomotopy R M).h₂ ≫ F.map (twoTensorKernelComplex R M).g
    have h := (twoTensorKernelHomotopy R M).comm₃
    simp only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
      ShortComplex.zero_τ₃, zero_add, add_zero] at h
    have e := congrArg F.map h
    simpa only [F.map_add, F.map_id, F.map_comp, zero_add, add_zero] using e

/-- Additive coefficient transport preserves the square-zero adjacent homotopy maps.

\(F(\sigma_M)F(\delta_M)=0\).

Source: derived here. -/
theorem mappedKernelHomotopy_square_zero :
    (twoTensorKernelHomotopy_map R M F).h₂ ≫
      (twoTensorKernelHomotopy_map R M F).h₁ = 0 := by
  change F.map (twoTensorKernelHomotopy R M).h₂ ≫
      F.map (twoTensorKernelHomotopy R M).h₁ = 0
  rw [← F.map_comp, twoTensorKernelHomotopy_square_zero, F.map_zero]

/-- The transported homotopy equates the homology maps of twice identity and zero.

\(H(2,1_{F(K_M)})=H(0)\).

Source: derived here. -/
theorem mappedKernelHomotopy_homologyMap
    [((twoTensorKernelComplex R M).map F).HasHomology] :
    ShortComplex.homologyMap ((2 : ℕ) • (𝟙 ((twoTensorKernelComplex R M).map F))) =
      ShortComplex.homologyMap
        (0 : (twoTensorKernelComplex R M).map F ⟶ (twoTensorKernelComplex R M).map F) :=
  (twoTensorKernelHomotopy_map R M F).homologyMap_congr

/-- Every mapped homology object has identity annihilated by two.

\(2,1_{H(F(K_M))}=0\).

Source: derived here. -/
theorem mappedKernelHomology_two_id_eq_zero
    [((twoTensorKernelComplex R M).map F).HasHomology] :
    (2 : ℕ) • (𝟙 ((twoTensorKernelComplex R M).map F).homology) = 0 := by
  have h := mappedKernelHomotopy_homologyMap R M F
  simpa only [two_nsmul, ShortComplex.homologyMap_add,
    ShortComplex.homologyMap_id, ShortComplex.homologyMap_zero] using h

end exteriorPower
