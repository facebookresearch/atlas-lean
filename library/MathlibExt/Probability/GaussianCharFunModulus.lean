/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import MathlibExt.Probability.CramerDecomposition

/-! A probability measure on `ℝ` is Gaussian if its characteristic function has modulus
`exp (k * t ^ 2)` at every real frequency `t` for some `k ≤ 0`. -/

open MeasureTheory

namespace ProbabilityTheory

/-- The Gaussian modulus of a real probability measure's characteristic function determines
Gaussianity, but not the mean. -/
public theorem isGaussian_of_norm_charFun_eq_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℝ} (hk : k ≤ 0) (h : ∀ t, ‖charFun μ t‖ = Real.exp (k * t ^ 2)) : IsGaussian μ := by
  -- The difference of independent copies has characteristic function `|φ(t)|²`.
  let v : NNReal := ⟨-4 * k, by linarith⟩
  have hi : IndepFun Prod.fst (fun p : ℝ × ℝ => -p.2) (μ.prod μ) :=
    indepFun_prod (X := id) (Y := fun z : ℝ => -z) measurable_id measurable_id.neg
  have hsum : HasLaw (fun p : ℝ × ℝ => p.1 + -p.2) (gaussianReal 0 v) (μ.prod μ) := by
    refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun t => ?_)⟩
    rw [hi.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop), Pi.mul_apply]
    have hneg := charFun_map_mul_comp (μ := μ.prod μ) measurable_snd.aemeasurable (-1) t
    simp only [neg_one_mul, measurePreserving_snd.map_eq, charFun_neg] at hneg
    rw [measurePreserving_fst.map_eq, hneg, Complex.mul_conj', h, charFun_gaussianReal]
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1
    rw [show (v : ℝ) = -4 * k from rfl]
    push_cast
    ring
  have hg := (MathlibExt.Probability.CramerDecompositionWanted.cramer_decomposition
    measurable_fst (by fun_prop) hi hsum.hasGaussianLaw).1
  simpa only [measurePreserving_fst.map_eq] using hg.isGaussian_map

end ProbabilityTheory
