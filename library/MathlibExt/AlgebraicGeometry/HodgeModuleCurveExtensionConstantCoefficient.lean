/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

/-!
# Constant coefficients in Deligne lattice coordinates

On the image of the power-series lattice in the meromorphic connection space, the constant
Laurent coefficient, expressed in the chosen coordinates, is the power-series constant
coefficient in each coordinate.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

open CategoryTheory MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

/-- **Constant coefficients of regular lattice vectors.** After embedding a vector of power
series into Laurent series, its constant coefficient in the chosen coordinates is the
coordinatewise power-series constant coefficient. -/
theorem constantCoefficient_latticeEmbedding_apply {V : ModuleCat.{0} ℚ}
    (C : RationalComplexification V) {r : ℕ}
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r))
    (q : Fin r → LocalPowerSeries) (i : Fin r) :
    e (constantCoefficient C e (latticeEmbedding r q)) i = PowerSeries.constantCoeff (q i) := by
  simp only [constantCoefficient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change ((q i : LaurentSeries ℂ)).coeff 0 = _
  simpa only [Int.natCast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    LaurentSeries.coeff_coe_powerSeries (q i) 0

/-- **Constant sections in the Hodge lattice.** If a fixed vector is in the extended
Hodge step `-p` throughout a ball of positive radius about zero, its coordinatewise constant
power series represents an element of the completed lattice at degree `p`. The ball need not
lie in the unit disk; a ball contained in the unit disk is a special case. -/
theorem latticeEmbedding_const_mem_hodgeLattice {V : ModuleCat.{0} ℚ}
    (C : RationalComplexification V) {r : ℕ}
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) {w : ℤ}
    {H : PolarizedPeriodVariation C e w} {b : ℕ} (E : PeriodExtension C e H b) (p : ℤ)
    (v : C.complexSpace) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ t ∈ Metric.ball (0 : ℂ) ε, v ∈ E.F t (-p)) :
    latticeEmbedding r (fun i ↦ PowerSeries.C (e v i)) ∈ hodgeLattice C e H b E p := by
  apply Submodule.subset_span
  -- Shrink the radius to `min ε 1`, so that the ball lies in the unit disk.
  refine ⟨min ε 1, lt_min hε one_pos, fun t ht ↦ ?_, fun _ ↦ e v, differentiableOn_const (e v),
    ?_, ?_⟩
  · have : ‖t‖ < min ε 1 := by simpa using ht
    exact lt_of_lt_of_le this (min_le_right _ _)
  · intro t ht
    simpa only [e.symm_apply_apply] using hv t (Metric.ball_subset_ball (min_le_left _ _) ht)
  · congr 1
    funext i
    ext n
    rw [taylorSection, PowerSeries.coeff_C, PowerSeries.coeff_mk, iteratedDeriv_const]
    split_ifs with hn
    · simp [hn]
    · simp

end MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
