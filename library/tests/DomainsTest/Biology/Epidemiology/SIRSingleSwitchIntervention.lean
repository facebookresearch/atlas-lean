/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for the single-switch intervention in the SIR model: non-vacuity witnesses for
admissible controls and controlled trajectories; invariance of the first integral under
`σ = σ₀` against its strict increase under `σ = 0`; the conventions of the final susceptible
fraction; the two switching-time regimes (`t* = 0` below the threshold, also above the
herd-immunity level `1/σ₀`, and `t* ∈ (0, T)` above it); the exact single-switch integral; and
the optimality of `t*` among single switches. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SIRSingleSwitchIntervention

open MathlibExt.Biology.Epidemiology.SIR Domains.Biology.Epidemiology.SIRSingleSwitchIntervention

/-! ### Controls and trajectories -/

/-- The zero control and the single-switch controls are admissible. -/
example : IsAdmissibleControl 3 1 (fun _ => 0) :=
  ⟨measurable_const, Eventually.of_forall fun _ _ => ⟨le_rfl, by norm_num⟩⟩

example : IsAdmissibleControl 3 1 (singleSwitchControl 3 (1 / 2)) :=
  isAdmissibleControl_singleSwitchControl (by norm_num) 1 (1 / 2)

/-- The single-switch control is `σ₀` before the switch and `0` from the switch on. -/
example : singleSwitchControl 3 (1 / 2) 0 = 3 ∧ singleSwitchControl 3 (1 / 2) (1 / 2) = 0 ∧
    singleSwitchControl 3 (1 / 2) 1 = 0 := by
  norm_num [singleSwitchControl]

/-- **Non-vacuity of controlled trajectories.** Under the control `singleSwitchControl σ₀ 0`
(`σ = 0` on `[0, T]`), `x ≡ x₀` and `y(t) = y₀ e^{-γ t}` is a controlled trajectory. -/
theorem noIntervention_isControlledSolution (σ₀ γ T x₀ y₀ : ℝ) :
    IsControlledSolution γ T (singleSwitchControl σ₀ 0) (fun _ => x₀)
      (fun t => y₀ * exp (-(γ * t))) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := by fun_prop
  susceptible_eq t ht := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le ht.1] at hs
      simp [singleSwitchControl, not_lt.2 hs.1]
  infected_eq t ht := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => y₀ * exp (-(γ * s)))
        (-(γ * (y₀ * exp (-(γ * s))))) s := fun s _ => by
      have := ((hasDerivAt_id' s).const_mul γ).fun_neg.exp.const_mul y₀
      convert this using 1
      ring
    rw [intervalIntegral.integral_congr (g := fun s => -(γ * (y₀ * exp (-(γ * s))))) fun s hs => ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
    · simp
    · rw [uIcc_of_le ht.1] at hs
      simp [singleSwitchControl, not_lt.2 hs.1]

/-! ### The first integral: invariant under `σ = σ₀`, strictly increasing under `σ = 0` -/

/-- Along the uncontrolled flow (`σ = σ₀`) the rate `γ y (σ₀ - σ₀) μ` vanishes, so the first
integral is constant. -/
example {γ σ₀ : ℝ} {S I R : ℝ → ℝ} (h : IsSolution (γ * σ₀) γ 1 S I R) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral σ₀ (S t) (I t) = firstIntegral σ₀ (S 0) (I 0) := by
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun τ => firstIntegral σ₀ (S τ) (I τ)) 0 s := fun s hs => by
    have hS := h.hasDerivAt_susceptible s hs
    have hI := h.hasDerivAt_infected s hs
    rw [div_one] at hS hI
    have := hasDerivWithinAt_firstIntegral (σ₀ := σ₀) (u := univ) hS.hasDerivWithinAt
      hI.hasDerivWithinAt
    rwa [hasDerivWithinAt_univ, sub_self, mul_zero, zero_mul] at this
  exact constant_of_has_deriv_right_zero (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- Under `σ = 0` from `(x₀, y₀) = (99/100, 1/100)` with `σ₀ = 3`, `γ = 1`, `T = 1`, the first
integral and the final susceptible fraction strictly increase, and the library's bound
`x∞(x₀, y₀) ≤ x∞(x(T), y(T)) < 1/σ₀` holds. -/
example :
    firstIntegral 3 (99 / 100) (1 / 100) <
        firstIntegral 3 (99 / 100) (1 / 100 * exp (-1)) ∧
      finalSusceptible 3 (99 / 100) (1 / 100) <
        finalSusceptible 3 (99 / 100) (1 / 100 * exp (-1)) ∧
      finalSusceptible 3 (99 / 100) (1 / 100 * exp (-1)) < 1 / 3 := by
  have hsol := noIntervention_isControlledSolution 3 1 1 (99 / 100) (1 / 100)
  have hσ := isAdmissibleControl_singleSwitchControl (σ₀ := 3) (by norm_num) 1 0
  have hμ := hsol.firstIntegral_eq_mul_exp hσ zero_le_one ⟨zero_le_one, le_rfl⟩
  simp only [mul_zero, neg_zero, exp_zero, mul_one, one_mul] at hμ
  have hpos : 0 < ∫ s in (0 : ℝ)..1,
      1 / 100 * exp (-(1 * s)) * (3 - singleSwitchControl 3 0 s) := by
    rw [hsol.integral_singleSwitch (by norm_num) one_pos ⟨le_rfl, zero_le_one⟩]
    norm_num
  have hlt : firstIntegral 3 (99 / 100) (1 / 100) <
      firstIntegral 3 (99 / 100) (1 / 100 * exp (-1)) := by
    rw [hμ]
    exact lt_mul_of_one_lt_right (mul_pos (by norm_num) (exp_pos _))
      (one_lt_exp_iff.2 (by simpa using hpos))
  refine ⟨hlt, (finalSusceptible_lt_finalSusceptible_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (show (0 : ℝ) < 1 / 100 * exp (-1) by positivity)).2 hlt, ?_⟩
  exact (finalSusceptible_spec (by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 100 * exp (-1) by positivity)).2.1

/-! ### The final susceptible fraction -/

/-- At the epidemic state `(99/100, 1/100)` with `σ₀ = 3`: `0 < x∞ < 1/3`, `x∞` solves
`x∞ e^{-3 x∞} = μ`, and `-3 x∞` is the principal Lambert branch value at `-3 μ`. -/
example : 0 < finalSusceptible 3 (99 / 100) (1 / 100) ∧
    finalSusceptible 3 (99 / 100) (1 / 100) < 1 / 3 ∧
    -1 < -(3 * finalSusceptible 3 (99 / 100) (1 / 100)) ∧
    MetaMathlibExt.lambertMap (-(3 * finalSusceptible 3 (99 / 100) (1 / 100))) =
      -(3 * firstIntegral 3 (99 / 100) (1 / 100)) := by
  obtain ⟨h0, h1, -⟩ := finalSusceptible_spec (σ₀ := 3) (x := 99 / 100) (by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨h2, h3⟩ := lambertMap_neg_mul_finalSusceptible (σ₀ := 3) (x := 99 / 100) (by norm_num)
    (show (0 : ℝ) < 1 / 100 by norm_num)
  exact ⟨h0, h1, h2, h3⟩

/-- Edge conventions: `x∞` of the first-integral value `0` is `0`; at the boundary
`σ₀ m = e^{-1}` it is the root `1/σ₀`; beyond the boundary it is the convention `1/σ₀`. -/
example : finalSusceptibleOfFirstIntegral 3 0 = 0 := by
  have := finalSusceptibleOfFirstIntegral_mul_exp (σ₀ := 3) (z := 0) (by norm_num)
    ⟨le_rfl, by norm_num⟩
  simpa using this

example : finalSusceptibleOfFirstIntegral 1 (exp (-1)) = 1 := by
  have := finalSusceptibleOfFirstIntegral_mul_exp (σ₀ := 1) (z := 1) one_pos
    ⟨zero_le_one, by norm_num⟩
  simpa using this

example : finalSusceptibleOfFirstIntegral 2 1 = 1 / 2 := by
  have : ¬ -exp (-1) < -(2 * 1 : ℝ) := by
    have := exp_pos (-1)
    have : exp (-1) < 1 := exp_lt_one_iff.2 (by norm_num)
    linarith
  simp only [finalSusceptibleOfFirstIntegral, this, dite_false]

/-- Uniqueness: a root in `[0, 1/σ₀]` of `z e^{-σ₀ z} = μ(x, y)` is `x∞(x, y)`, while the larger
root `x` of `z e^{-σ₀ z} = μ(x, 0)` for `x > 1/σ₀` is not. -/
example : finalSusceptible 3 (1 / 6) 0 = 1 / 6 := by
  refine (eq_finalSusceptible (by norm_num) ⟨by norm_num, by norm_num⟩ ?_).symm
  simp [firstIntegral]

example : finalSusceptible 3 (1 / 2) 0 ≠ 1 / 2 := by
  intro h
  have hb : 3 * firstIntegral 3 (1 / 2) 0 ≤ exp (-1) := by
    have h1 := add_one_le_exp (1 / 2 : ℝ)
    have h2 : exp (1 / 2 : ℝ) * exp (-(3 * (1 / 2 + 0))) = exp (-1) := by
      rw [← exp_add]
      norm_num
    unfold firstIntegral
    nlinarith [exp_pos (-(3 * (1 / 2 + 0) : ℝ))]
  have hmem := (finalSusceptibleOfFirstIntegral_spec (σ₀ := 3) (by norm_num)
    (mul_pos (by norm_num) (exp_pos _) : 0 < firstIntegral 3 (1 / 2) 0).le hb).1
  change finalSusceptible 3 (1 / 2) 0 ∈ Icc 0 (1 / 3) at hmem
  rw [h] at hmem
  norm_num at hmem

/-! ### The two switching-time regimes (`σ₀ = 3`, `γ = 1`, `T = 1`) -/

private theorem threshold_bounds :
    1 / 3 ≤ switchingThreshold 3 1 1 0 ∧ switchingThreshold 3 1 1 0 < 2 / 3 := by
  have he : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    linarith [add_one_lt_exp one_ne_zero]
  have he0 := exp_pos (-1)
  unfold switchingThreshold
  simp only [one_mul, sub_zero]
  constructor
  · exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  · rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith

/-- Below the threshold (`x₀ = 1/10 ≤ 1 / (3 (1 - e^{-1}))`): the switching time is `0`, it is
the only one, and the uncontrolled trajectory stays below the moving threshold on `(0, 1)`. -/
example {S I R : ℝ → ℝ} (h : IsSolution (1 * 3) 1 1 S I R) (hS : S 0 = 1 / 10)
    (hI : 0 < I 0) :
    IsSwitchingTime 3 1 1 S 0 ∧ (∀ t, IsSwitchingTime 3 1 1 S t → t = 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, S t < switchingThreshold 3 1 1 t := by
  have h0 : S 0 ≤ switchingThreshold 3 1 1 0 := by
    rw [hS]
    linarith [threshold_bounds.1]
  have hS0 : 0 < S 0 := by rw [hS]; norm_num
  obtain ⟨t, ht, huniq⟩ := existsUnique_isSwitchingTime h one_pos (by norm_num) one_pos hS0 hI
  have hz : IsSwitchingTime 3 1 1 S 0 := Or.inl ⟨h0, rfl⟩
  refine ⟨hz, fun t' ht' => (huniq t' ht').trans (huniq 0 hz).symm, fun t ht => ?_⟩
  exact lt_switchingThreshold_of_le h one_pos (by norm_num) one_pos hS0 hI h0 ht

private theorem half_le_threshold : 1 / 2 ≤ switchingThreshold 3 1 1 0 := by
  have he : 1 / 3 < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
    norm_num
    exact exp_one_lt_three
  have he1 : exp (-1) < 1 := exp_lt_one_iff.2 (by norm_num)
  unfold switchingThreshold
  simp only [one_mul, sub_zero]
  rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
  nlinarith

/-- Between the herd-immunity level and the threshold (`1/3 < x₀ = 1/2 ≤ 1 / (3 (1 - e^{-1}))`,
as `e < 3`): although `x₀ > 1/σ₀`, so the herd-immunity rule `x₀ ≤ 1/σ₀` fails, condition (21)
holds, `0` is a switching time and it is the only one. -/
example {S I R : ℝ → ℝ} (h : IsSolution (1 * 3) 1 1 S I R) (hS : S 0 = 1 / 2)
    (hI : 0 < I 0) :
    1 / 3 < S 0 ∧ S 0 ≤ switchingThreshold 3 1 1 0 ∧ IsSwitchingTime 3 1 1 S 0 ∧
      ∀ t, IsSwitchingTime 3 1 1 S t → t = 0 := by
  have h0 : S 0 ≤ switchingThreshold 3 1 1 0 := hS ▸ half_le_threshold
  have hS0 : 0 < S 0 := by rw [hS]; norm_num
  obtain ⟨t, -, huniq⟩ := existsUnique_isSwitchingTime h one_pos (by norm_num) one_pos hS0 hI
  have hz : IsSwitchingTime 3 1 1 S 0 := Or.inl ⟨h0, rfl⟩
  exact ⟨by rw [hS]; norm_num, h0, hz, fun t' ht' => (huniq t' ht').trans (huniq 0 hz).symm⟩

/-- Above the threshold (`x₀ = 99/100 > 1 / (3 (1 - e^{-1}))`): `0` is not the switching time,
the switching time lies in `(0, 1)`, the uncontrolled trajectory meets the moving threshold there,
and the derivative of the single-switch objective vanishes there. -/
example {S I R : ℝ → ℝ} (h : IsSolution (1 * 3) 1 1 S I R) (hS : S 0 = 99 / 100)
    (hI : 0 < I 0) :
    ¬ IsSwitchingTime 3 1 1 S 0 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, IsSwitchingTime 3 1 1 S t ∧
      S t = switchingThreshold 3 1 1 t ∧
      3 * I t * (3 * S t * (1 - exp (-(1 * (1 - t)))) - 1) = 0 := by
  have h0 : switchingThreshold 3 1 1 0 < S 0 := by
    rw [hS]
    linarith [threshold_bounds.2]
  have hS0 : 0 < S 0 := by rw [hS]; norm_num
  obtain ⟨t, ht, -⟩ := existsUnique_isSwitchingTime h one_pos (by norm_num) one_pos hS0 hI
  have hnot : ¬ IsSwitchingTime 3 1 1 S 0 := by
    rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
    · exact absurd h1 (not_le.2 h0)
    · exact lt_irrefl 0 h1.1
  rcases ht with ⟨h1, -⟩ | ⟨-, htm, heq⟩
  · exact absurd h1 (not_le.2 h0)
  · have hst : IsSwitchingTime 3 1 1 S t := Or.inr ⟨h0, htm, heq⟩
    exact ⟨hnot, t, htm, hst, heq,
      (singleSwitchIntegral_deriv_eq_zero_iff h one_pos (by norm_num) hS0 hI htm).2 hst⟩

/-! ### The single-switch objective -/

/-- On the no-intervention trajectory (switch at `τ = 0`), the single-switch formula gives
`∫₀¹ y (3 - σ) = 3 y₀ (1 - e^{-1})`. -/
example : ∫ s in (0 : ℝ)..1, 1 / 100 * exp (-(1 * s)) * (3 - singleSwitchControl 3 0 s) =
    3 / 100 * (1 - exp (-1)) := by
  rw [(noIntervention_isControlledSolution 3 1 1 (99 / 100) (1 / 100)).integral_singleSwitch
    (by norm_num) one_pos ⟨le_rfl, zero_le_one⟩]
  norm_num

/-- Above the threshold, switching at `t*` beats switching at `0` (no intervention after `0`):
`x∞` at the end of the window is strictly larger. -/
example {S I R : ℝ → ℝ} (h : IsSolution (1 * 3) 1 1 S I R) (hS : S 0 = 99 / 100)
    (hI : 0 < I 0) : ∃ tstar ∈ Ioo (0 : ℝ) 1, ∃ xs ys x y : ℝ → ℝ,
      IsControlledSolution 1 1 (singleSwitchControl 3 tstar) xs ys ∧
      IsControlledSolution 1 1 (singleSwitchControl 3 0) x y ∧
      finalSusceptible 3 (x 1) (y 1) < finalSusceptible 3 (xs 1) (ys 1) := by
  have h0 : switchingThreshold 3 1 1 0 < S 0 := by
    rw [hS]
    linarith [threshold_bounds.2]
  have hS0 : 0 < S 0 := by rw [hS]; norm_num
  obtain ⟨t, ht, -⟩ := existsUnique_isSwitchingTime h one_pos (by norm_num) one_pos hS0 hI
  have htm : t ∈ Ioo (0 : ℝ) 1 := by
    rcases ht with ⟨h1, -⟩ | ⟨-, htm, -⟩
    · exact absurd h1 (not_le.2 h0)
    · exact htm
  obtain ⟨xs, ys, hs, hbs, -⟩ := exists_isControlledSolution_singleSwitch h (by norm_num)
    (Ioo_subset_Icc_self htm)
  obtain ⟨x, y, hc, hb, -⟩ := exists_isControlledSolution_singleSwitch (τ := 0) h (by norm_num)
    ⟨le_rfl, zero_le_one⟩
  refine ⟨t, htm, xs, ys, x, y, hs, hc, ?_⟩
  exact finalSusceptible_singleSwitch_lt h one_pos (by norm_num) one_pos hS0 hI ht hs
    (hbs 0 ⟨le_rfl, htm.1.le⟩).1 (hbs 0 ⟨le_rfl, htm.1.le⟩).2 (hbs t ⟨htm.1.le, le_rfl⟩).2 hc
    (hb 0 ⟨le_rfl, le_rfl⟩).1 (hb 0 ⟨le_rfl, le_rfl⟩).2 (hb 0 ⟨le_rfl, le_rfl⟩).2
    ⟨le_rfl, zero_le_one⟩ htm.1.ne

/-- The uncontrolled flow from `(99/100, 1/100)` with `σ₀ = 3`, `γ = 1` tends to
`x∞(99/100, 1/100)`. -/
example : ∃ S I R : ℝ → ℝ, IsSolution (1 * 3) 1 1 S I R ∧
    Tendsto S atTop (𝓝 (finalSusceptible 3 (99 / 100) (1 / 100))) := by
  obtain ⟨S, I, R, h, hS, hI, hR, -⟩ :=
    exists_isSolution_nonneg (β := 1 * 3) (γ := 1) (N := 1) zero_le_one (S₀ := 99 / 100)
      (I₀ := 1 / 100) (R₀ := 0) (by norm_num) (by norm_num) le_rfl
  refine ⟨S, I, R, h, ?_⟩
  have := tendsto_finalSusceptible_of_isSolution h one_pos (by norm_num) (by rw [hS]; norm_num)
    (by rw [hI]; norm_num) (by rw [hR])
  rwa [hS, hI] at this

end DomainsTest.Biology.Epidemiology.SIRSingleSwitchIntervention
