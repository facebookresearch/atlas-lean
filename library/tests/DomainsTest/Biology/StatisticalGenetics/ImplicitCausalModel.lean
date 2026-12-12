/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ImplicitCausalModel

/-!
# Tests for implicit causal models with a global confounder

* the universal approximation of a mechanism with the logistic activation, and the failure of the
  hypothesis for a constant activation;
* the interventional law of a small structural model with Bernoulli noise;
* the hypotheses of the Bernstein–von Mises theorem in the model without parameters.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
open Domains.Biology.StatisticalGenetics.ImplicitCausalModel

namespace DomainsTest.Biology.StatisticalGenetics.ImplicitCausalModel

/-- The logistic activation is bounded, nonconstant and continuous, so every continuous mechanism
on the unit interval is approximated by a one-hidden-layer network with logistic units. -/
example : ∃ (m : ℕ) (v : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 1)) (c : Fin m → ℝ),
    ∀ x ∈ MathlibExt.Analysis.HausdorffMomentsWanted.Analysis.cube 1,
      |x 0 ^ 2 - ∑ i, v i * (1 / (1 + Real.exp (-(inner ℝ (w i) x + c i))))| < 1 / 10 := by
  have hpos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x => by positivity
  refine mechanism_approximation (σ := fun x : ℝ => 1 / (1 + Real.exp (-x)))
    (continuous_const.div (by fun_prop) fun x => (hpos x).ne') ⟨1, fun x => ?_⟩ ⟨0, 1, ?_⟩ ?_
    (by norm_num)
  · rw [abs_of_pos (by have := hpos x; positivity), div_le_iff₀ (hpos x)]
    have := Real.exp_pos (-x)
    linarith
  · simp only [neg_zero, Real.exp_zero]
    intro h
    have hp := hpos 1
    have : Real.exp (-1) = 1 := by
      have h' := h
      rw [div_eq_div_iff (by norm_num) hp.ne'] at h'
      linarith
    have h1 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  · exact (continuous_pow 2 |>.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous)).continuousOn

/-- A constant activation is a polynomial, so the hypothesis of the approximation theorem fails. -/
example : ¬ ∃ a b : ℝ, (fun _ : ℝ => (1 : ℝ)) a ≠ (fun _ : ℝ => (1 : ℝ)) b := by
  simp

/-- The activation `x ↦ x` is unbounded. -/
example : ¬ ∃ C : ℝ, ∀ x : ℝ, |x| ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (|C| + 1)
  rw [abs_of_nonneg (by positivity)] at h
  linarith [le_abs_self C]

/-! ### A small structural model -/

/-- The noise of both mechanisms is a fair coin. -/
noncomputable def coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

/-- With `x = ε_x` and `y = x xor ε_y`, the law of `y` after `do(x = true)` gives `false` with
probability `1/2`: it is the law of `ε_y xor true`, and `ε_y` is a fair coin. -/
example : doLaw coin (fun (e : Bool) (x : Bool) (_ : Unit) => xor e x) () true {false} = 1 / 2 := by
  have hm : Measurable fun e : Bool => xor e true := measurable_from_top
  rw [doLaw, Measure.map_apply hm (measurableSet_singleton _)]
  have : (fun e : Bool => xor e true) ⁻¹' {false} = {true} := by
    ext e; cases e <;> simp
  rw [this, coin]
  simp

/-- The genotype `x = ε_x` is a fair coin: its law is `coin`. -/
example : marginalX coin (fun (e : Bool) (_ : Unit) => e) () = coin := by
  simp [marginalX]

/-- The back-door identity `individualLaw_apply` in the same model: `x = ε_x` and
`y = x xor ε_y` have `x = true` and `y = false` with probability `1/4`
(`P(x = true) P(y = false | do(x = true)) = 1/2 · 1/2`). -/
example : individualLaw coin coin (fun (e : Bool) (_ : Unit) => e)
    (fun (e x : Bool) (_ : Unit) => xor e x) () {(true, false)} = 1 / 4 := by
  rw [individualLaw_apply Measurable.of_discrete Measurable.of_discrete
    (measurableSet_singleton _)]
  have hco : marginalX coin (fun (e : Bool) (_ : Unit) => e) () = coin := by
    simp [marginalX]
  have key : ∀ f : Bool → ℝ≥0∞, ∫⁻ x, f x ∂coin = 1 / 2 * (f true + f false) := by
    intro f
    rw [coin, lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_bool]
    rfl
  have h1 : doLaw coin (fun (e x : Bool) (_ : Unit) => xor e x) () true {false} = 1 / 2 := by
    have hm : Measurable fun e : Bool => xor e true := measurable_from_top
    rw [doLaw, Measure.map_apply hm (measurableSet_singleton _)]
    have : (fun e : Bool => xor e true) ⁻¹' {false} = {true} := by
      ext e; cases e <;> simp
    rw [this, coin]
    simp
  have h2 : {y | (true, y) ∈ ({(true, false)} : Set (Bool × Bool))} = {false} := by
    ext y; cases y <;> simp
  have h0 : {y | (false, y) ∈ ({(true, false)} : Set (Bool × Bool))} = ∅ := by
    ext y; simp
  rw [hco, key, h2, h0, h1]
  simp
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-! ### The hypotheses of the Bernstein–von Mises theorem without parameters -/

/-- The model with no parameter (`k = 0`) and a single observation point, with the point mass as
dominating measure and the density `1`. -/
noncomputable def pointModel : DensityModel 0 Unit where
  μ := Measure.dirac ()
  sigmaFinite := inferInstance
  p := fun _ _ => 1
  measurable := measurable_const
  nonneg := fun _ _ => zero_le_one
  lintegral_eq_one := fun _ => by simp

/-- The hypotheses `BvMConditions` are satisfiable: they hold in the model without parameters,
with the prior `volume` on the one-point parameter space (differentiability in quadratic mean
and the Fisher information are trivial there). -/
example : BvMConditions pointModel (volume : Measure (Param 0)) 0 := by
  have hsub : ∀ ϑ : Param 0, ϑ = 0 := fun ϑ => Subsingleton.elim _ _
  have hvol : (volume : Measure (Param 0)) univ = 1 := by
    rw [volume_euclideanSpace_eq_dirac]
    simp
  refine ⟨⟨fun _ => 0, measurable_const, by simp, ?_, by simp⟩, ?_, ?_⟩
  · have h : 𝓝[≠] (0 : Param 0) = ⊥ := by
      have : ({0}ᶜ : Set (Param 0)) = ∅ := by
        ext x; simp [hsub x]
      rw [nhdsWithin, this]; simp
    rw [DensityModel.IsDQM, h]
    exact tendsto_bot
  · intro ε hε
    refine ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp
    · have hempty : {ϑ : Param 0 | ε ≤ ‖ϑ - 0‖} = ∅ := by
        ext ϑ; simp [hsub ϑ, not_le.mpr hε]
      simp only [hempty, iSup_emptyset]
      exact tendsto_const_nhds
  · refine ⟨⟨hvol⟩, fun _ => 1, measurable_const, fun _ => zero_le_one, ?_, continuousAt_const,
      one_pos⟩
    simp

end DomainsTest.Biology.StatisticalGenetics.ImplicitCausalModel
