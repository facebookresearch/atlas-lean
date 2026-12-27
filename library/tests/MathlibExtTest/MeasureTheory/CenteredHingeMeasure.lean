/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.CenteredHingeMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Rat

open MeasureTheory Set
open scoped NNReal

local notation "H[" μ "]" => (fun t : ℝ => ∫ x : ℝ, max (x - t) 0 - max x 0 ∂μ)

-- Jiří Lebl, Basic Analysis I, v6.3, §4.1, Exercise 4.1.9, p. 160 asks for boundedness of
-- the derivative of a differentiable Lipschitz function. Here its Lipschitz constant is a bound.
example {f : ℝ → ℝ} {K : ℝ≥0} (_hf : Differentiable ℝ f) (hK : LipschitzWith K f) :
    ∀ t, |deriv f t| ≤ K := fun _ => norm_deriv_le_of_lipschitz hK

-- At the lower of two unit atoms, the left slope counts both atoms; the right counts only one.
example : let μ := Measure.dirac (0 : ℝ) + Measure.dirac 2
    HasDerivWithinAt H[μ] (-1) (Ioi 0) 0 ∧ HasDerivWithinAt H[μ] (-2) (Iio 0) 0 := by
  intro μ; have h := μ.centered_hinge_one_sided 0
  norm_num [μ, measureReal_def, Measure.dirac_apply, Set.indicator_apply, ENNReal.toReal_add] at h ⊢
  exact h

-- The same curve is not differentiable at the upper atom but is differentiable between atoms.
example : let μ := Measure.dirac (0 : ℝ) + Measure.dirac 2
    ¬ DifferentiableAt ℝ H[μ] 2 ∧ DifferentiableAt ℝ H[μ] 1 := by
  intro μ; rw [μ.differentiableAt_centered_hinge_iff, μ.differentiableAt_centered_hinge_iff]
  norm_num [μ, Measure.dirac_apply, Set.indicator_apply]

-- A genuinely infinite first moment: mass 2⁻ⁿ at 2ⁿ contributes one at every n. The
-- uncentered positive-part payoff is not integrable, but the centered curve is differentiable
-- at zero because the measure has no atom there.
example : let m (n : ℕ) := ((2 : ENNReal)⁻¹ ^ n) • Measure.dirac ((2 : ℝ) ^ n)
    let μ := Measure.sum m
    ¬ Integrable (fun x : ℝ => max x 0) μ ∧ DifferentiableAt ℝ H[μ] 0 := by
  intro m μ
  have mass : μ univ = 2 := by
    change Measure.sum m univ = 2
    simp [Measure.sum_apply, m]
  let : IsFiniteMeasure μ := ⟨by rw [mass]; norm_num⟩
  constructor
  · intro h
    have hh := (integrable_sum_measure_iff.mp h).2
    have he (n : ℕ) : (∫ x, ‖max x 0‖ ∂m n) = 1 := by
      simp [m, integral_smul_measure, integral_dirac, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
    change Summable (fun n : ℕ => ∫ x, ‖max x 0‖ ∂m n) at hh
    simp_rw [he] at hh; simp [summable_const_iff] at hh
  · apply (μ.differentiableAt_centered_hinge_iff _).mpr
    change Measure.sum m {0} = 0
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    simp [m]

-- Rational thresholds suffice for finite measures; their masses need not agree in advance.
example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ℚ, H[μ] q = H[ν] q) : μ = ν := by
  apply (μ.eq_iff_centered_hinge_eqOn_dense ν (Rat.denseRange_cast (𝕜 := ℝ))).mpr
  rintro _ ⟨q, rfl⟩; exact h q

-- One-sided samples need not suffice: an atom at zero is invisible for all t ≥ 0.
example : EqOn H[Measure.dirac (0 : ℝ)] H[(0 : Measure ℝ)] (Ici 0) ∧
    Measure.dirac (0 : ℝ) ≠ 0 := by
  constructor
  · intro t ht; simp [integral_dirac, max_eq_right (neg_nonpos.mpr ht)]
  · intro h
    have onRat := ((Measure.dirac (0 : ℝ)).eq_iff_centered_hinge_eqOn_dense
      (0 : Measure ℝ) (Rat.denseRange_cast (𝕜 := ℝ))).mp h
    have atNeg := onRat (show (-1 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) from ⟨-1, by norm_num⟩)
    norm_num [integral_dirac] at atNeg
