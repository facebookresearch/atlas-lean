/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for forward Kolmogorov flows

* The two-state chain that jumps from `0` to `1` at rate `1` has the forward flow
  `(e^{-t}, 1 - e^{-t})` on `[0, 1]`; the column-vector equation `p' = Q p` would give
  `(1 - 2 e^{-t}, 0)` instead.
* The chain that jumps from `0` to `1` at the time-dependent rate `2t` has the forward flow
  `(e^{-t²}, 1 - e^{-t²})`, so the forward equation reads `Q(t)` at the current time.
* A row vector that jumps at the left endpoint is no flow, although it solves the equation on
  the open interval; the constant point mass at `0` is continuous but is no flow of the jump.
* The indicator of `[0, 1]` is a flow of the zero matrix on `[0, 1]`: no derivative is asked at
  the endpoints.
* The theorems: conservation of mass and nonnegativity along the two-state flow, and a flow of
  `jumpRates` from an arbitrary initial vector.
-/

@[expose] public section

open ProbabilityTheory Set Matrix

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow

/-- The rate matrix of the chain that jumps from `0` to `1` at rate `1`. -/
def jumpRates : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => !![-1, 1; 0, 0]

/-- The forward flow `(e^{-t}, 1 - e^{-t})` of `jumpRates` from the point mass at `0`. -/
noncomputable def jumpFlow (t : ℝ) : Fin 2 → ℝ := ![Real.exp (-t), 1 - Real.exp (-t)]

/-- `(e^{-t}, 1 - e^{-t})` solves the forward equation of `jumpRates`. -/
theorem isForwardFlow_jumpFlow : IsForwardFlow jumpRates 0 1 jumpFlow := by
  refine ⟨(continuous_pi fun i => ?_).continuousOn, fun t _ => ?_⟩
  · fin_cases i
    · exact (Real.continuous_exp.comp continuous_neg)
    · exact continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  · rw [hasDerivAt_pi]
    intro i
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    fin_cases i
    · simpa [jumpFlow, jumpRates, vecMul, dotProduct, Fin.sum_univ_two] using he
    · simpa [jumpFlow, jumpRates, vecMul, dotProduct, Fin.sum_univ_two] using he.const_sub 1

/-- The column-vector equation fails for `jumpFlow` at `t = 1/2`: `(Q p)₀ = 1 - 2 e^{-1/2}` is not
`p₀' = -e^{-1/2}`. -/
example : ¬ HasDerivAt jumpFlow (jumpRates (1 / 2) *ᵥ jumpFlow (1 / 2)) (1 / 2) := by
  intro h
  have h1 := (isForwardFlow_jumpFlow.2 (1 / 2) ⟨by norm_num, by norm_num⟩).unique h
  have h2 := congrFun h1 0
  simp [jumpFlow, jumpRates, vecMul, mulVec, dotProduct, Fin.sum_univ_two] at h2
  linarith [Real.exp_lt_one_iff.mpr (show (-2⁻¹ : ℝ) < 0 by norm_num)]

/-- A vector that jumps at the left endpoint is no flow of the zero matrix on `[0, 1]`. -/
example : ¬ IsForwardFlow (fun _ => 0) 0 1
    (fun t => fun _ : Fin 1 => if t = 0 then (1 : ℝ) else 0) := by
  intro h
  have hc := (continuous_apply (0 : Fin 1)).continuousAt.comp_continuousWithinAt
    (h.1 0 ⟨le_rfl, zero_le_one⟩)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
  have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have hmem : min (δ / 2) 1 ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, min_le_right _ _⟩
  have hd : dist (min (δ / 2) 1) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have := hδ' hmem hd
  simp [hpos.ne', Real.dist_eq] at this
  norm_num at this

/-- The constant point mass at `0` does not solve the forward equation of `jumpRates`: it would
have to lose mass at rate `1`. -/
example : ¬ IsForwardFlow jumpRates 0 1 (fun _ => ![1, 0]) := by
  intro h
  have h1 := (h.2 (1 / 2) ⟨by norm_num, by norm_num⟩).unique
    (hasDerivAt_const (1 / 2 : ℝ) (![1, 0] : Fin 2 → ℝ))
  have h2 := congrFun h1 0
  simp [jumpRates, vecMul, dotProduct, Fin.sum_univ_two] at h2

/-- The indicator of `[0, 1]` is a flow of the zero matrix on `[0, 1]`, although it has no
derivative at `0` and `1`. -/
example : IsForwardFlow (fun _ => 0) 0 1
    (fun t => fun _ : Fin 2 => (Icc (0 : ℝ) 1).indicator 1 t) := by
  refine ⟨(continuousOn_const (c := fun _ : Fin 2 => (1 : ℝ))).congr fun t ht => ?_,
    fun t ht => ?_⟩
  · funext i
    simp [indicator_of_mem ht]
  · have heq : (fun t => fun _ : Fin 2 => (Icc (0 : ℝ) 1).indicator 1 t) =ᶠ[nhds t]
        fun _ => fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      funext i
      simp [indicator_of_mem (Ioo_subset_Icc_self hs)]
    simpa using (hasDerivAt_const t (fun _ : Fin 2 => (1 : ℝ))).congr_of_eventuallyEq heq

/-- The rate `2t` from `0` to `1`, which depends on time. -/
def rampRates : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![-(2 * t), 2 * t; 0, 0]

/-- The forward flow `(e^{-t²}, 1 - e^{-t²})` of `rampRates` from the point mass at `0`. -/
noncomputable def rampFlow (t : ℝ) : Fin 2 → ℝ := ![Real.exp (-(t * t)), 1 - Real.exp (-(t * t))]

/-- `rampFlow` solves the forward equation of the time-dependent `rampRates`, which reads `Q(t)`
at the current time. -/
example : IsForwardFlow rampRates 0 1 rampFlow := by
  refine ⟨(continuous_pi fun i => ?_).continuousOn, fun t _ => ?_⟩
  · fin_cases i
    · exact Real.continuous_exp.comp (continuous_id.mul continuous_id).neg
    · exact continuous_const.sub (Real.continuous_exp.comp (continuous_id.mul continuous_id).neg)
  · have he : HasDerivAt (fun s => Real.exp (-(s * s))) (-(2 * t) * Real.exp (-(t * t))) t := by
      convert (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).fun_neg).exp using 1
      ring
    have h0 : (rampFlow t ᵥ* rampRates t) 0 = -(2 * t) * Real.exp (-(t * t)) := by
      simp [rampFlow, rampRates, vecMul, dotProduct, Fin.sum_univ_two]
      ring
    have h1 : (rampFlow t ᵥ* rampRates t) 1 = -(-(2 * t) * Real.exp (-(t * t))) := by
      simp [rampFlow, rampRates, vecMul, dotProduct, Fin.sum_univ_two]
      ring
    have hd0 : HasDerivAt (fun s => rampFlow s 0) ((rampFlow t ᵥ* rampRates t) 0) t := by
      rw [h0]
      simpa [rampFlow] using he
    have hd1 : HasDerivAt (fun s => rampFlow s 1) ((rampFlow t ᵥ* rampRates t) 1) t := by
      rw [h1]
      simpa [rampFlow] using he.const_sub 1
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hd0, hd1]

/-- Mass is conserved along `jumpFlow`. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∑ i, jumpFlow t i = 1 := by
  rw [isForwardFlow_jumpFlow.sum_eq (fun s _ i => by fin_cases i <;> simp [jumpRates]) t ht]
  simp [jumpFlow]

/-- `jumpFlow` stays nonnegative on `[0, 1]`. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) : 0 ≤ jumpFlow t i := by
  refine isForwardFlow_jumpFlow.nonneg (M := 1)
    (fun s _ i j hij => by fin_cases i <;> fin_cases j <;> simp [jumpRates] at hij ⊢)
    (fun s _ i j => by fin_cases i <;> fin_cases j <;> simp [jumpRates])
    (fun i => by fin_cases i <;> simp [jumpFlow]) t ht i

/-- Every initial vector starts a flow of a continuous matrix function. -/
example (v : Fin 2 → ℝ) : ∃ p : ℝ → Fin 2 → ℝ, IsForwardFlow jumpRates 0 1 p ∧ p 0 = v :=
  exists_isForwardFlow zero_le_one continuousOn_const v

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
