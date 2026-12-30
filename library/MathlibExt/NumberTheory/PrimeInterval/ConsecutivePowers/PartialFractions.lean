/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannXi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith

/-!
# A one-sided partial-fraction inequality for the Riemann zeta function

For `re s > 1` and any finite set `S` of zeros of `ζ` with positive real part, the sum over `S`
of the real parts of `1 / (s - z)`, each weighted by the order of the zero, is at most
`re (ζ'/ζ (s)) + re (1 / (s - 1)) + (re ψ(s/2 + 1) - log π) / 2`, where `ψ` is the digamma
function (`riemannZeta_partial_fraction_le`).

The module also proves, for the Riemann xi function `ξ`:

* `logDeriv_riemannXi_eq`: the formula for `ξ'/ξ (s)` on `re s > 1`;
* `riemannXi_growth`: `‖ξ(z)‖ ≤ exp (C R log R)` on the discs `‖z - 2‖ ≤ 2 R`, `R ≥ 2`;
* `riemannXi_zero_sum_approx`: `ξ'/ξ (s) - ξ'/ξ (1 - s)` is a limit of finite sums of
  `m(ρ) (1 / (s - ρ) - 1 / (1 - s - ρ))` over zeros `ρ` of `ξ`.
-/

namespace MetaMathlibExt

open RiemannXi

open Real in
private lemma xi_factor {s : ℂ} (hs : 1 < s.re) :
    riemannXi s = (s - 1) * (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg := Complex.Gamma_ne_zero_of_re_pos (s := s / 2) (by simp; linarith)
  have hp : (π : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast pi_ne_zero))
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    Complex.Gammaℝ_def, Complex.Gamma_add_one _ (by simp [hs0])]
  field_simp

open Real in
private lemma xi_log_deriv {s : ℂ} (hs : 1 < s.re) :
    deriv riemannXi s / riemannXi s = deriv riemannZeta s / riemannZeta s + 1 / (s - 1) +
      (Complex.digamma (s / 2 + 1) - (log π : ℂ)) / 2 := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hs' := sub_ne_zero.mpr hs1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hpow : (π : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp)
  have hg := Complex.Gamma_ne_zero_of_re_pos (s := s / 2 + 1) (by simp; linarith)
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  have hd := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (Or.inl hp)
  have hΓ := (Complex.differentiableAt_Gamma (s / 2 + 1) (by
    intro m he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt.comp s
      (((hasDerivAt_id' s).div_const 2).add_const 1)
  have h := ((((hasDerivAt_id' s).sub_const 1).mul hd).mul hΓ).mul
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have he : riemannXi =ᶠ[nhds s] fun z : ℂ =>
      (z - 1) * (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz'
    exact xi_factor hz'
  rw [(h.congr_of_eventuallyEq he).deriv, xi_factor hs, Complex.digamma_def, logDeriv_apply,
    Complex.ofReal_log pi_pos.le]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  generalize Complex.Gamma (s / 2 + 1) = g at hg ⊢
  field_simp [hg]
  ring

/-- For `re s > 1`, the logarithmic derivative of `ξ` at `s` is
`ζ'(s)/ζ(s) + 1/(s - 1) + (ψ(s/2 + 1) - log π)/2`, where `ψ` is the digamma function. -/
public theorem logDeriv_riemannXi_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannXi s = deriv riemannZeta s / riemannZeta s + 1 / (s - 1) +
      (Complex.digamma (s / 2 + 1) - (Real.log Real.pi : ℂ)) / 2 := by
  rw [logDeriv_apply]
  exact xi_log_deriv hs

/-- The functional equation `ξ(1 - s) = ξ(s)` gives `ξ'/ξ (1 - s) = -ξ'/ξ (s)`. -/
public theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv riemannXi (1 - s) = -logDeriv riemannXi s := by
  have hd : HasDerivAt (fun w => riemannXi (1 - w)) (-deriv riemannXi (1 - s)) s := by
    have h1 := (differentiable_riemannXi (1 - s)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h3 := h1.comp s h2
    rw [mul_neg_one] at h3
    exact h3
  have hfun : (fun w => riemannXi (1 - w)) = riemannXi := funext riemannXi_one_sub
  rw [hfun] at hd
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, riemannXi_one_sub]
  ring

/-- A zero `z` of `ζ` with `re z > 0` is a zero of `ξ`, of the same order. -/
public theorem riemannXi_eq_zero_and_order_eq {z : ℂ} (hz : riemannZeta z = 0)
    (hre : 0 < z.re) :
    riemannXi z = 0 ∧ analyticOrderNatAt riemannXi z = analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hre
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : ∀ᶠ w in nhds z, w ≠ 0 ∧ w ≠ 1 ∧ w ∈ {w : ℂ | 0 < w.re} :=
    (eventually_ne_nhds hz0).and ((eventually_ne_nhds hz1).and (hopen.eventually_mem hre))
  have hloc : riemannXi =ᶠ[nhds z]
      (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) * riemannZeta := by
    filter_upwards [hev] with w hw
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos hw.2.2
    rw [riemannXi_eq_mul_completedRiemannZeta hw.1 hw.2.1, Pi.mul_apply,
      riemannZeta_def_of_ne_zero hw.1]
    field_simp
  have hdiff : DifferentiableOn ℂ (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w)
      {w : ℂ | 0 < w.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have hw' : 0 < w.re := hw
    have hgam : DifferentiableAt ℂ Complex.Gamma (w / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h := congrArg Complex.re hm
      simp at h
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hG : DifferentiableAt ℂ Complex.Gammaℝ w := by
      have he : Complex.Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
        funext Complex.Gammaℝ_def
      rw [he]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)).mul
        (hgam.comp w (differentiableAt_id.div_const 2))
    exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).div_const 2).mul hG
  have hg : AnalyticAt ℂ (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) z :=
    hdiff.analyticAt (hopen.mem_nhds hre)
  have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  have hg0 : (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) z ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) two_ne_zero)
      (Complex.Gammaℝ_ne_zero_of_re_pos hre)
  refine ⟨?_, ?_⟩
  · rw [hloc.eq_of_nhds, Pi.mul_apply, hz, mul_zero]
  · unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hloc, analyticOrderAt_mul hg hζ,
      hg.analyticOrderAt_eq_zero.mpr hg0, zero_add]

/-- `ξ` vanishes to the same order at `z` and at `1 - z`. -/
public theorem analyticOrderNatAt_riemannXi_one_sub (z : ℂ) :
    analyticOrderNatAt riemannXi (1 - z) = analyticOrderNatAt riemannXi z := by
  have hg : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have hg' : deriv (fun w : ℂ => 1 - w) z ≠ 0 := by
    rw [((hasDerivAt_id' z).const_sub 1).deriv]
    norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) hg hg'
  have hfun : (riemannXi ∘ fun w : ℂ => 1 - w) = riemannXi := funext riemannXi_one_sub
  rw [hfun] at h
  unfold analyticOrderNatAt
  rw [h]

/-- The zeros of `ξ` in a closed disc form a finite set. -/
private theorem riemannXi_zeros_finite (c : ℂ) (R : ℝ) :
    {z : ℂ | z ∈ Metric.closedBall c R ∧ riemannXi z = 0}.Finite := by
  have hsub : {z : ℂ | z ∈ Metric.closedBall c R ∧ riemannXi z = 0} ⊆
      Metric.closedBall c R ∩ riemannZetaZeros := by
    rintro z ⟨hz, hxi⟩
    refine ⟨hz, mem_riemannZetaZeros.mpr ?_⟩
    obtain ⟨h0, h1⟩ := riemannXi_mem_strip hxi
    have hz0 : z ≠ 0 := by rintro rfl; simp at h0
    have hz1 : z ≠ 1 := by rintro rfl; simp at h1
    rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1] at hxi
    have hc : completedRiemannZeta z = 0 := by
      rcases mul_eq_zero.mp hxi with h | h
      · exact absurd h (div_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) two_ne_zero)
      · exact h
    rw [riemannZeta_def_of_ne_zero hz0, hc, zero_div]
  exact (isCompact_closedBall c R).inter_riemannZetaZeros_finite.subset hsub

/-- For `1/4 ≤ σ ≤ n`, `Γ(σ) ≤ 4 (n + 1)!`. -/
private theorem Gamma_le_four_mul_factorial {σ : ℝ} {n : ℕ} (hσ : 1 / 4 ≤ σ) (hn : σ ≤ n) :
    Real.Gamma σ ≤ 4 * ((n + 1).factorial : ℝ) := by
  have hσ0 : 0 < σ := by linarith
  have h1 : Real.Gamma (σ + 1) = σ * Real.Gamma σ := Real.Gamma_add_one hσ0.ne'
  have h2 : Real.Gamma (σ + 1 + 1) = (σ + 1) * Real.Gamma (σ + 1) :=
    Real.Gamma_add_one (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmono : Real.Gamma (σ + 1 + 1) ≤ Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by push_cast; linarith)) (by push_cast; linarith)
  rw [Real.Gamma_nat_eq_factorial] at hmono
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hprod : Real.Gamma (σ + 1 + 1) = (σ + 1) * σ * Real.Gamma σ := by rw [h2, h1]; ring
  rw [hprod] at hmono
  have h516 : (5 : ℝ) / 16 ≤ (σ + 1) * σ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (by linarith : (0 : ℝ) ≤ σ + 5 / 4)]
  have hF : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_right h516 hG.le]

section ZetaBound

open Real MeasureTheory MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

end ZetaBound

/-- On `re z ≥ 1/2`, with `re z / 2 ≤ n`, `|ξ(z)| ≤ (|z| / 2) · 4 (n + 1)! · (|z| + 66)⁵`. -/
private theorem riemannXi_norm_le_right {z : ℂ} (hz : 1 / 2 ≤ z.re) {n : ℕ} (hn : z.re / 2 ≤ n) :
    ‖riemannXi z‖ ≤ ‖z‖ / 2 * (4 * ((n + 1).factorial : ℝ)) * (‖z‖ + 66) ^ 5 := by
  have hf1 : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hz1 : z = 1
  · subst hz1
    have h1 : riemannXi 1 = 1 / 2 := by simp [riemannXi]
    rw [h1]
    norm_num
    nlinarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    linarith
  have hB : (64 : ℝ) ≤ ‖z‖ + 66 := by linarith [norm_nonneg z]
  have hζ := norm_riemannZeta₁_le_pow_five hB (by linarith : -1 ≤ z.re)
    (by linarith : ‖z‖ + 2 ≤ ‖z‖ + 66)
  have hre : (z / 2).re = z.re / 2 := by simp
  have hΓ : ‖Complex.Gamma (z / 2)‖ ≤ 4 * ((n + 1).factorial : ℝ) := by
    refine (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans ?_
    rw [hre]
    exact Gamma_le_four_mul_factorial (by linarith) hn
  have hpi : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    have : (-z / 2).re = -(z.re / 2) := by simp; ring
    rw [this]
    linarith
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < z.re)
  have hΛ : completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
    rw [riemannZeta_def_of_ne_zero hz0]
    field_simp
  have hxi : riemannXi z =
      z / 2 * ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) * riemannZeta₁ z := by
    rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1, riemannZeta₁_eq_sub_one_mul hz1, hΛ,
      Complex.Gammaℝ_def]
    ring
  have hzn : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_two]
  rw [hxi, norm_mul, norm_mul, norm_mul, hzn]
  have hprod : ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖ ≤
      4 * ((n + 1).factorial : ℝ) := by
    calc ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖
        ≤ 1 * (4 * ((n + 1).factorial : ℝ)) := mul_le_mul hpi hΓ (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hζ (norm_nonneg _)
    (by positivity)

/-- There is `C > 0` such that `‖ξ(z)‖ ≤ exp (C R log R)` for all `R ≥ 2` and all `z` with
`‖z - 2‖ ≤ 2 R`. -/
public theorem riemannXi_growth : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ z : ℂ,
    ‖z - 2‖ ≤ 2 * R → ‖riemannXi z‖ ≤ Real.exp (C * R * Real.log R) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro R hR z hz
  have hRpos : 0 < R := by linarith
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hRL : 1 ≤ R * Real.log R := by nlinarith
  have hRhalf : R / 2 ≤ R * Real.log R := by
    nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr (hl2.trans hlogR))]
  obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w : ℂ, riemannXi z = riemannXi w ∧ 1 / 2 ≤ w.re ∧
      ‖w‖ ≤ 2 * R + 3 := by
    have hz' : ‖z‖ ≤ 2 * R + 2 := by
      have h := norm_add_le (z - 2) 2
      rw [sub_add_cancel, Complex.norm_two] at h
      linarith
    rcases le_or_gt (1 / 2) z.re with h | h
    · exact ⟨z, rfl, h, by linarith⟩
    · refine ⟨1 - z, (riemannXi_one_sub z).symm, ?_, ?_⟩
      · rw [Complex.sub_re, Complex.one_re]; linarith
      · have h1 := norm_sub_le (1 : ℂ) z
        rw [norm_one] at h1
        linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, R + 2 ≤ n ∧ (n : ℝ) ≤ R + 3 :=
    ⟨⌈R⌉₊ + 2, by push_cast; linarith [Nat.le_ceil R],
      by push_cast; linarith [Nat.ceil_lt_add_one hRpos.le]⟩
  have hwre : w.re / 2 ≤ n := by
    have := Complex.re_le_norm w
    linarith
  rw [hw1]
  refine (riemannXi_norm_le_right hw2 hwre).trans ?_
  have hA : ‖w‖ / 2 * 4 ≤ Real.exp (4 * R + 6) := by
    have := Real.add_one_le_exp (4 * R + 6)
    linarith [norm_nonneg w]
  have hB : (‖w‖ + 66) ^ 5 ≤ Real.exp (5 * (2 * R + 69)) := by
    have h1 : ‖w‖ + 66 ≤ Real.exp (2 * R + 69) := by
      have := Real.add_one_le_exp (2 * R + 69); linarith
    calc (‖w‖ + 66) ^ 5 ≤ Real.exp (2 * R + 69) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = Real.exp (5 * (2 * R + 69)) := by rw [← Real.exp_nat_mul]; norm_num
  have hF : ((n + 1).factorial : ℝ) ≤ Real.exp (9 * R * Real.log R) := by
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.factorial_le_pow (n + 1)
    have h2 : ((n + 1 : ℕ) : ℝ) ^ (n + 1) =
        Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hm]
    have hn3 : ((n + 1 : ℕ) : ℝ) ≤ 3 * R := by push_cast; linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog3 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 3 * Real.log R := by
      have h5 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (3 * R) := Real.log_le_log hm hn3
      rw [Real.log_mul (by norm_num) hRpos.ne'] at h5
      linarith
    have hlogn0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hprod : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ 9 * R * Real.log R := by
      calc ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (3 * R) * (3 * Real.log R) :=
            mul_le_mul hn3 hlog3 hlogn0 (by linarith)
        _ = 9 * R * Real.log R := by ring
    calc ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := h1
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := h2
      _ ≤ Real.exp (9 * R * Real.log R) := Real.exp_le_exp.mpr hprod
  have hE : Real.exp (4 * R + 6) * Real.exp (9 * R * Real.log R) *
      Real.exp (5 * (2 * R + 69)) ≤ Real.exp (1000 * R * Real.log R) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc ‖w‖ / 2 * (4 * ((n + 1).factorial : ℝ)) * (‖w‖ + 66) ^ 5
      = (‖w‖ / 2 * 4) * ((n + 1).factorial : ℝ) * (‖w‖ + 66) ^ 5 := by ring
    _ ≤ Real.exp (4 * R + 6) * Real.exp (9 * R * Real.log R) *
        Real.exp (5 * (2 * R + 69)) := by gcongr
    _ ≤ _ := hE

/-- An entire function with finite order `n` at `a` is `(z - a) ^ n` times an entire function
that does not vanish at `a`. -/
private theorem exists_pow_mul_of_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ)
    (ha : analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a) ^ analyticOrderNatAt f a * g z := by
  have hfa : AnalyticAt ℂ f a := hf.analyticAt a
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = analyticOrderNatAt f a := ⟨_, rfl⟩
  rw [← hn]
  have hord : analyticOrderAt f a = n := by rw [hn]; exact (ENat.natCast_toNat ha).symm
  obtain ⟨g0, hg0a, hg0ne, hfg⟩ := hfa.analyticOrderAt_eq_natCast.mp hord
  let G : ℂ → ℂ := Function.update (fun z => f z / (z - a) ^ n) a (g0 a)
  have hGa : G a = g0 a := by simp [G]
  have hGz : ∀ z, z ≠ a → G z = f z / (z - a) ^ n := fun z hz => by simp [G, hz]
  have hfa0 : f a = (a - a) ^ n * g0 a := by
    have h := hfg.self_of_nhds
    rwa [smul_eq_mul] at h
  refine ⟨G, ?_, by rw [hGa]; exact hg0ne, fun z => ?_⟩
  · intro z
    by_cases hz : z = a
    · rw [hz]
      have hev : G =ᶠ[nhds a] g0 := by
        filter_upwards [hfg] with w hw
        by_cases hw' : w = a
        · rw [hw']; exact hGa
        · rw [hGz w hw', hw, smul_eq_mul,
            mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr hw'))]
      exact hg0a.differentiableAt.congr_of_eventuallyEq hev
    · have hev : G =ᶠ[nhds z] fun w => f w / (w - a) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact hGz w hw
      have hd : DifferentiableAt ℂ (fun w => f w / (w - a) ^ n) z :=
        (hf z).div (by fun_prop) (pow_ne_zero n (sub_ne_zero.mpr hz))
      exact hd.congr_of_eventuallyEq hev
  · by_cases hz : z = a
    · rw [hz, hGa]; exact hfa0
    · rw [hGz z hz]
      have hp : (z - a) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hz)
      field_simp

/-- An entire function divided by `∏_{ρ ∈ Z} (z - ρ) ^ m(ρ)`, where `m(ρ)` is its order at `ρ`
(finite at every `ρ ∈ Z`), is again entire and does not vanish on `Z`. -/
private theorem exists_factor_of_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, fun ρ hρ => by simp at hρ, fun z => by simp⟩
  | @insert a Z ha ih =>
    have hfinZ : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ :=
      fun ρ hρ => hfin ρ (Finset.mem_insert_of_mem hρ)
    obtain ⟨g1, hg1, hg1Z, hfac1⟩ := ih hfinZ
    have hPa : (∏ ρ ∈ Z, (a - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro ρ hρ
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha (by rw [h]; exact hρ)))
    have hP_an : AnalyticAt ℂ (fun z => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) a := by
      fun_prop
    have hfeq : f = (fun z => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g1 := funext hfac1
    have hord1 : analyticOrderAt g1 a = analyticOrderAt f a := by
      rw [hfeq, analyticOrderAt_mul hP_an (hg1.analyticAt a),
        hP_an.analyticOrderAt_eq_zero.mpr hPa, zero_add]
    have hfin1 : analyticOrderAt g1 a ≠ ⊤ := by
      rw [hord1]; exact hfin a (Finset.mem_insert_self a Z)
    have hnat : analyticOrderNatAt g1 a = analyticOrderNatAt f a := by
      unfold analyticOrderNatAt; rw [hord1]
    obtain ⟨g2, hg2, hg2a, hfac2⟩ := exists_pow_mul_of_order hg1 a hfin1
    refine ⟨g2, hg2, ?_, fun z => ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with h | h
      · rw [h]; exact hg2a
      · intro h0
        apply hg1Z ρ h
        rw [hfac2 ρ, h0, mul_zero]
    · rw [Finset.prod_insert ha, hfac1 z, hfac2 z, hnat]
      ring

/-- Dividing `ξ` by its zeros in the closed disc of radius `R` around `2`, each repeated
according to its order, leaves an entire function without zeros in that disc. -/
private theorem riemannXi_factor (R : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) ∧
      ∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z := by
  have han : AnalyticOnNhd ℂ riemannXi Set.univ := fun z _ => differentiable_riemannXi.analyticAt z
  have h2 : analyticOrderAt riemannXi 2 ≠ ⊤ := by
    rw [(han 2 trivial).analyticOrderAt_eq_zero.mpr
      (riemannXi_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  have hfin : ∀ ρ ∈ Z, analyticOrderAt riemannXi ρ ≠ ⊤ := fun ρ _ =>
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2)
      (Set.mem_univ ρ) h2
  obtain ⟨g, hg, hgZ, hfac⟩ := exists_factor_of_order differentiable_riemannXi Z hfin
  refine ⟨g, hg, fun z hz => ?_, hfac⟩
  by_cases hxz : riemannXi z = 0
  · exact hgZ z ((hZ z).mpr ⟨hz, hxz⟩)
  · intro hg0
    apply hxz
    rw [hfac z, hg0, mul_zero]

/-- If `ξ = (∏_{ρ ∈ Z} (z - ρ) ^ m(ρ)) g` with `g` entire, then at every `w` with `ξ w ≠ 0` the
logarithmic derivative of `ξ` is `∑_{ρ ∈ Z} m(ρ) / (w - ρ)` plus that of `g`. -/
private theorem logDeriv_riemannXi_factor {Z : Finset ℂ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfac : ∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z)
    {w : ℂ} (hw : riemannXi w ≠ 0) :
    logDeriv riemannXi w =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (w - ρ)) + logDeriv g w := by
  have hL : logDeriv riemannXi w =
      logDeriv ((fun z => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g) w := by
    congr 1
    funext z
    rw [Pi.mul_apply, hfac z]
  rw [hfac w] at hw
  obtain ⟨hP, hgw⟩ := mul_ne_zero_iff.mp hw
  have hne : ∀ ρ ∈ Z, (fun z : ℂ => (z - ρ) ^ analyticOrderNatAt riemannXi ρ) w ≠ 0 :=
    fun ρ hρ => Finset.prod_ne_zero_iff.mp hP ρ hρ
  have hdiff : ∀ ρ ∈ Z,
      DifferentiableAt ℂ (fun z : ℂ => (z - ρ) ^ analyticOrderNatAt riemannXi ρ) w :=
    fun ρ _ => by fun_prop
  have hlogP : logDeriv (fun z => ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) w =
      ∑ ρ ∈ Z, logDeriv (fun z : ℂ => (z - ρ) ^ analyticOrderNatAt riemannXi ρ) w := by
    rw [← logDeriv_prod hne hdiff]
    congr 1
    funext z
    simp only [Finset.prod_apply]
  have hterm : ∀ ρ ∈ Z, logDeriv (fun z : ℂ => (z - ρ) ^ analyticOrderNatAt riemannXi ρ) w =
      (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (w - ρ)) := by
    intro ρ _
    rw [logDeriv_fun_pow (by fun_prop) _, logDeriv_apply, deriv_sub_const, deriv_id'']
  rw [hL, logDeriv_mul w hP hgw (by fun_prop) (hg w), hlogP, Finset.sum_congr rfl hterm]

/-- Cauchy's estimate one order higher: a function bounded by `M` and holomorphic on the open
disc of radius `r` around `c` has second derivative at most `25 M / r²` on the closed disc of
radius `r / 2`. -/
private theorem norm_deriv_deriv_le {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hM : ∀ z ∈ Metric.ball c r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z - c‖ ≤ r / 2) : ‖deriv (deriv f) z‖ ≤ 25 * M / r ^ 2 := by
  have hρ : 0 < r / 5 := by positivity
  have hsub : ∀ w : ℂ, ‖w - c‖ ≤ 7 * r / 10 → Metric.closedBall w (r / 5) ⊆ Metric.ball c r := by
    intro w hw y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - c‖ = ‖(y - w) + (w - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - w‖ + ‖w - c‖ := norm_add_le _ _
      _ < r := by linarith
  have h1 : ∀ w : ℂ, ‖w - c‖ ≤ 7 * r / 10 → ‖deriv f w‖ ≤ M / (r / 5) := by
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hf.diffContOnCl_ball (hsub w hw))
    intro y hy
    exact hM y (hsub w hw (Metric.sphere_subset_closedBall hy))
  have h2 : ‖deriv (deriv f) z‖ ≤ M / (r / 5) / (r / 5) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      ((hf.deriv Metric.isOpen_ball).diffContOnCl_ball (hsub z (by linarith)))
    intro y hy
    apply h1
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ 7 * r / 10 := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  calc ‖deriv (deriv f) z‖ ≤ M / (r / 5) / (r / 5) := h2
    _ = 25 * M / r ^ 2 := by field_simp; ring

/-- The quotient `g` of the factorization grows at most like `exp (C R log R)` relative to its
value at `2` on the closed disc of radius `R` around `2`. -/
private theorem log_norm_factor_le : ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (Z : Finset ℂ) (g : ℂ → ℂ),
    (∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) →
    Differentiable ℂ g → (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) →
    (∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z) →
    ∀ z ∈ Metric.closedBall (2 : ℂ) R, Real.log ‖g z‖ ≤ Real.log ‖g 2‖ + C * R * Real.log R := by
  obtain ⟨C0, _, hgrowth⟩ := riemannXi_growth
  have hxi2 : riemannXi 2 ≠ 0 := riemannXi_ne_zero_of_one_le_re (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C0 + |Real.log ‖riemannXi 2‖| / (2 * Real.log 2), ?_⟩
  intro R hR Z g hZ hg hg0 hfac z hz
  have hRpos : 0 < R := by linarith
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ ρ ∈ Z, analyticOrderNatAt riemannXi ρ := ⟨_, rfl⟩
  have hRN : 0 < R ^ N := pow_pos hRpos N
  have hρ2 : ∀ ρ ∈ Z, ‖ρ - 2‖ ≤ R := by
    intro ρ hρ
    have h := ((hZ ρ).mp hρ).1
    rwa [Metric.mem_closedBall, dist_eq_norm] at h
  have hPlow : ∀ w : ℂ, ‖w - 2‖ = 2 * R →
      R ^ N ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt riemannXi ρ‖ := by
    intro w hw
    rw [norm_prod, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => pow_nonneg hRpos.le _) (fun ρ hρ => ?_)
    rw [norm_pow]
    apply pow_le_pow_left₀ hRpos.le
    have h1 := norm_sub_norm_le (w - 2) (ρ - 2)
    rw [sub_sub_sub_cancel_right] at h1
    linarith [hρ2 ρ hρ]
  have hPhigh : ‖∏ ρ ∈ Z, ((2 : ℂ) - ρ) ^ analyticOrderNatAt riemannXi ρ‖ ≤ R ^ N := by
    rw [norm_prod, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun ρ _ => norm_nonneg _) (fun ρ hρ => ?_)
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_sub_rev]
    exact hρ2 ρ hρ
  have hgcirc : ∀ w ∈ frontier (Metric.ball (2 : ℂ) (2 * R)),
      ‖g w‖ ≤ Real.exp (C0 * R * Real.log R) / R ^ N := by
    intro w hw
    rw [frontier_ball (2 : ℂ) (by linarith : (2 * R) ≠ 0), Metric.mem_sphere,
      dist_eq_norm] at hw
    have hxi := hgrowth R hR w hw.le
    rw [hfac w, norm_mul] at hxi
    rw [le_div_iff₀ hRN]
    calc ‖g w‖ * R ^ N
        ≤ ‖g w‖ * ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt riemannXi ρ‖ :=
          mul_le_mul_of_nonneg_left (hPlow w hw) (norm_nonneg _)
      _ = ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt riemannXi ρ‖ * ‖g w‖ := mul_comm _ _
      _ ≤ _ := hxi
  have hz2 : z ∈ closure (Metric.ball (2 : ℂ) (2 * R)) := by
    rw [closure_ball (2 : ℂ) (by linarith : (2 * R) ≠ 0)]
    exact Metric.closedBall_subset_closedBall (by linarith) hz
  have hgz := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hg.diffContOnCl hgcirc hz2
  have hgz0 : 0 < ‖g z‖ := norm_pos_iff.mpr (hg0 z hz)
  have hE : Real.log ‖g z‖ ≤ C0 * R * Real.log R - N * Real.log R := by
    have h := Real.log_le_log hgz0 hgz
    rwa [Real.log_div (Real.exp_pos _).ne' hRN.ne', Real.log_exp, Real.log_pow] at h
  have hg2 : ‖riemannXi 2‖ / R ^ N ≤ ‖g 2‖ := by
    rw [div_le_iff₀ hRN]
    calc ‖riemannXi 2‖
        = ‖∏ ρ ∈ Z, ((2 : ℂ) - ρ) ^ analyticOrderNatAt riemannXi ρ‖ * ‖g 2‖ := by
          rw [hfac 2, norm_mul]
      _ ≤ R ^ N * ‖g 2‖ := mul_le_mul_of_nonneg_right hPhigh (norm_nonneg _)
      _ = ‖g 2‖ * R ^ N := mul_comm _ _
  have hxi2pos : 0 < ‖riemannXi 2‖ := norm_pos_iff.mpr hxi2
  have h2low : Real.log ‖riemannXi 2‖ - N * Real.log R ≤ Real.log ‖g 2‖ := by
    have h := Real.log_le_log (div_pos hxi2pos hRN) hg2
    rwa [Real.log_div hxi2pos.ne' hRN.ne', Real.log_pow] at h
  have hRlog : 2 * Real.log 2 ≤ R * Real.log R := by nlinarith
  have habs : -Real.log ‖riemannXi 2‖ ≤
      |Real.log ‖riemannXi 2‖| / (2 * Real.log 2) * (R * Real.log R) := by
    have h1 : -Real.log ‖riemannXi 2‖ ≤ |Real.log ‖riemannXi 2‖| := neg_le_abs _
    have h2 : |Real.log ‖riemannXi 2‖| ≤
        |Real.log ‖riemannXi 2‖| / (2 * Real.log 2) * (R * Real.log R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hRlog (abs_nonneg _)
    linarith
  have hexp : (C0 + |Real.log ‖riemannXi 2‖| / (2 * Real.log 2)) * R * Real.log R =
      C0 * R * Real.log R + |Real.log ‖riemannXi 2‖| / (2 * Real.log 2) * (R * Real.log R) := by
    ring
  rw [hexp]
  linarith

/-- Quantitative form of the analytic core: on the closed disc of radius `R / 4` around `2`, the
logarithmic derivative of the quotient `g` is Lipschitz with constant `K log R / R`. -/
private theorem logDeriv_factor_diff_le : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 2 ≤ R →
    ∀ (Z : Finset ℂ) (g : ℂ → ℂ),
    (∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) →
    Differentiable ℂ g → (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) →
    (∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z) →
    ∀ a b : ℂ, ‖a - 2‖ ≤ R / 4 → ‖b - 2‖ ≤ R / 4 →
      ‖logDeriv g a - logDeriv g b‖ ≤ K * Real.log R / R * ‖a - b‖ := by
  obtain ⟨C, hC⟩ := log_norm_factor_le
  refine ⟨200 * max C 1, by positivity, ?_⟩
  intro R hR Z g hZ hg hg0 hfac a b ha hb
  have hRpos : 0 < R := by linarith
  have hR0 : R ≠ 0 := hRpos.ne'
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max C 1 * R * Real.log R := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hMdef]; exact mul_pos (mul_pos (lt_of_lt_of_le one_pos hC1) hRpos) hlogR
  obtain ⟨h, hh, -, hexp⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 2 R g
    hg.differentiableOn (fun z hz => hg0 z (Metric.ball_subset_closedBall hz))
    (Complex.log (g 2)) (Complex.exp_log (hg0 2 (Metric.mem_closedBall_self hRpos.le)))
    (Metric.mem_ball_self hRpos)
  have hre : ∀ z ∈ Metric.ball (2 : ℂ) R, (h z).re = Real.log ‖g z‖ := by
    intro z hz
    rw [← hexp z hz, Complex.norm_exp, Real.log_exp]
  have hderiv : ∀ z ∈ Metric.ball (2 : ℂ) R, deriv h z = logDeriv g z := by
    intro z hz
    have hhz : HasDerivAt h (deriv h z) z :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hev : (fun w => Complex.exp (h w)) =ᶠ[nhds z] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using hexp w hw
    have hgd : deriv g z = Complex.exp (h z) * deriv h z := by
      rw [← hev.deriv_eq, hhz.cexp.deriv]
    rw [logDeriv_apply, hgd, ← hexp z hz]
    field_simp
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, f = fun w => h (w + 2) - h 2 := ⟨_, rfl⟩
  have hmaps : Set.MapsTo (fun w : ℂ => w + 2) (Metric.ball (0 : ℂ) R)
      (Metric.ball (2 : ℂ) R) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    simpa using hw
  have hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    rw [hfdef]
    exact (hh.comp (differentiableOn_id.add_const 2) hmaps).sub_const _
  have hf0 : f 0 = 0 := by rw [hfdef]; simp
  have hfre : Set.MapsTo f (Metric.ball (0 : ℂ) R) {z | z.re ≤ M} := by
    intro w hw
    have hw2 : w + 2 ∈ Metric.ball (2 : ℂ) R := hmaps hw
    have h2 : (2 : ℂ) ∈ Metric.ball (2 : ℂ) R := Metric.mem_ball_self hRpos
    change (f w).re ≤ M
    rw [hfdef]
    simp only [Complex.sub_re]
    rw [hre _ hw2, hre _ h2]
    have hb := hC R hR Z g hZ hg hg0 hfac (w + 2) (Metric.ball_subset_closedBall hw2)
    have hRl : 0 ≤ R * Real.log R := mul_nonneg hRpos.le hlogR.le
    have hmono : C * R * Real.log R ≤ max C 1 * R * Real.log R := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hRl
    rw [hMdef]; linarith
  have hBC : ∀ w ∈ Metric.ball (0 : ℂ) (R / 2), ‖f w‖ ≤ 2 * M := by
    intro w hw
    have hw' : w ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball (by linarith) hw
    have hbc := Complex.borelCaratheodory hMpos hfd hfre hRpos hw'
    rw [hf0, norm_zero, zero_mul, zero_div, add_zero] at hbc
    have hwn : ‖w‖ < R / 2 := by simpa using hw
    have hden : 0 < R - ‖w‖ := by linarith
    refine hbc.trans ?_
    rw [div_le_iff₀ hden]
    nlinarith [mul_pos hMpos (by linarith : (0 : ℝ) < R - 2 * ‖w‖)]
  have hfd2 : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (R / 2)) :=
    hfd.mono (Metric.ball_subset_ball (by linarith))
  have hcauchy : ∀ w : ℂ, ‖w‖ ≤ R / 4 → ‖deriv (deriv f) w‖ ≤ 25 * (2 * M) / (R / 2) ^ 2 := by
    intro w hw
    exact norm_deriv_deriv_le (by linarith) hfd2 hBC (by rw [sub_zero]; linarith)
  have hdf : ∀ w ∈ Metric.ball (0 : ℂ) R, deriv f w = logDeriv g (w + 2) := by
    intro w hw
    have hw2 := hmaps hw
    have hhd : HasDerivAt h (deriv h (w + 2)) (w + 2) :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw2)).hasDerivAt
    have hfw : HasDerivAt f (deriv h (w + 2)) w := by
      rw [hfdef]
      exact (hhd.comp_add_const w 2).sub_const (h 2)
    rw [hfw.deriv, hderiv _ hw2]
  have hdd : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) R) :=
    hfd.deriv Metric.isOpen_ball
  have ha' : a - 2 ∈ Metric.closedBall (0 : ℂ) (R / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact ha
  have hb' : b - 2 ∈ Metric.closedBall (0 : ℂ) (R / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hb
  have hsubR : Metric.closedBall (0 : ℂ) (R / 4) ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
    (C := 25 * (2 * M) / (R / 2) ^ 2)
    (fun x hx => hdd.differentiableAt (Metric.isOpen_ball.mem_nhds (hsubR hx)))
    (fun x hx => hcauchy x (by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact hx))
    (convex_closedBall 0 (R / 4)) hb' ha'
  rw [hdf _ (hsubR ha'), hdf _ (hsubR hb'), sub_add_cancel, sub_add_cancel,
    show a - 2 - (b - 2) = a - b by ring] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  rw [hMdef]
  field_simp
  ring

/-- The analytic core: once the disc is large, the logarithmic derivative of the quotient `g`
takes values within `ε` of each other at `s` and `1 - s`. -/
private theorem logDeriv_factor_diff_small (s : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (Z : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) →
      Differentiable ℂ g → (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) →
      (∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z) →
      ‖logDeriv g s - logDeriv g (1 - s)‖ ≤ ε := by
  obtain ⟨K, hK, hKb⟩ := logDeriv_factor_diff_le
  refine ⟨max (max 2 (4 * (‖s - 2‖ + ‖1 - s - 2‖)))
    ((2 * K * ‖s - (1 - s)‖ / ε) ^ 2 + 1), ?_⟩
  intro R hR Z g hZ hg hg0 hfac
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRs : 4 * (‖s - 2‖ + ‖1 - s - 2‖) ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRe : (2 * K * ‖s - (1 - s)‖ / ε) ^ 2 + 1 ≤ R := le_trans (le_max_right _ _) hR
  have ha : ‖s - 2‖ ≤ R / 4 := by have := norm_nonneg (1 - s - 2); linarith
  have hb : ‖1 - s - 2‖ ≤ R / 4 := by have := norm_nonneg (s - 2); linarith
  refine (hKb R hR2 Z g hZ hg hg0 hfac s (1 - s) ha hb).trans ?_
  have hRpos : 0 < R := by linarith
  have hD := norm_nonneg (s - (1 - s))
  have hlog : Real.log R ≤ 2 * Real.sqrt R := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hRpos)
    rw [Real.log_sqrt hRpos.le] at h1
    linarith
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
  have hsqpos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  have hq : 0 ≤ 2 * K * ‖s - (1 - s)‖ / ε :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hK.le) hD) hε.le
  have hbig : 2 * K * ‖s - (1 - s)‖ / ε ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq hq]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : 2 * K * ‖s - (1 - s)‖ ≤ Real.sqrt R * ε := by
    rw [div_le_iff₀ hε] at hbig
    linarith
  have hnum : K * Real.log R * ‖s - (1 - s)‖ ≤ R * ε := by
    calc K * Real.log R * ‖s - (1 - s)‖ ≤ K * (2 * Real.sqrt R) * ‖s - (1 - s)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK.le) hD
      _ = Real.sqrt R * (2 * K * ‖s - (1 - s)‖) := by ring
      _ ≤ Real.sqrt R * (Real.sqrt R * ε) := mul_le_mul_of_nonneg_left h2 hsqpos.le
      _ = R * ε := by rw [← mul_assoc, hsq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hRpos, mul_comm ε R]
  exact hnum

/-- For `re s > 1`, every finite set `S` of zeros of `ξ` lies in a finite set `Z` of zeros of
`ξ` whose sum of `m(z) (1 / (s - z) - 1 / (1 - s - z))`, with `m(z)` the order of the zero,
is within `ε` of `ξ'/ξ (s) - ξ'/ξ (1 - s)`. -/
public theorem riemannXi_zero_sum_approx {s : ℂ} (hs : 1 < s.re) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannXi z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Finset ℂ, S ⊆ Z ∧ (∀ z ∈ Z, riemannXi z = 0) ∧
      ‖logDeriv riemannXi s - logDeriv riemannXi (1 - s) -
        ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℂ) * (1 / (s - z) - 1 / (1 - s - z))‖ ≤
          ε := by
  classical
  obtain ⟨R₀, hR₀⟩ := logDeriv_factor_diff_small s hε
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, R₀ ≤ R ∧ (∑ z ∈ S, ‖z - 2‖) ≤ R :=
    ⟨max R₀ _, le_max_left _ _, le_max_right _ _⟩
  have hSR : ∀ z ∈ S, z ∈ Metric.closedBall (2 : ℂ) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (Finset.single_le_sum (f := fun z : ℂ => ‖z - 2‖) (fun _ _ => norm_nonneg _) hz).trans
      hR2
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℂ,
      ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0 :=
    ⟨(riemannXi_zeros_finite 2 R).toFinset, fun z => by rw [Set.Finite.mem_toFinset]; rfl⟩
  obtain ⟨g, hg, hg0, hfac⟩ := riemannXi_factor R Z hZ
  have hs0 : riemannXi s ≠ 0 := riemannXi_ne_zero_of_one_le_re hs.le
  have hs1 : riemannXi (1 - s) ≠ 0 := by rw [riemannXi_one_sub]; exact hs0
  refine ⟨Z, fun z hz => (hZ z).mpr ⟨hSR z hz, hS z hz⟩, fun z hz => ((hZ z).mp hz).2, ?_⟩
  rw [logDeriv_riemannXi_factor hg hfac hs0, logDeriv_riemannXi_factor hg hfac hs1]
  have hsum : ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℂ) * (1 / (s - z) - 1 / (1 - s - z)) =
      ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℂ) * (1 / (s - z)) -
        ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℂ) * (1 / (1 - s - z)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hsum]
  have h := hR₀ R hR1 Z g hZ hg hg0 hfac
  convert h using 2
  ring

/-- **One-sided partial fractions for `ζ`.** For `re s > 1` and a finite set `S` of zeros of
`ζ` with positive real part, the sum over `S` of `m(z) re (1 / (s - z))`, with `m(z)` the order
of the zero, is at most `re (ζ'/ζ (s)) + re (1 / (s - 1)) + (re ψ(s/2 + 1) - log π) / 2`. -/
public theorem riemannZeta_partial_fraction_le {s : ℂ} (hs : 1 < s.re) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (s - z)).re ≤
      (deriv riemannZeta s / riemannZeta s).re + (1 / (s - 1)).re +
        ((Complex.digamma (s / 2 + 1)).re - Real.log Real.pi) / 2 := by
  classical
  have hnn (w : ℂ) (hw : 0 ≤ w.re) : 0 ≤ (1 / w).re := by
    rw [one_div, Complex.inv_re]
    exact div_nonneg hw (Complex.normSq_nonneg w)
  have hpos (z : ℂ) (hz : riemannXi z = 0) :
      0 ≤ (1 / (s - z)).re ∧ 0 ≤ (1 / (s - (1 - z))).re := by
    obtain ⟨h0, h1⟩ := riemannXi_mem_strip hz
    refine ⟨hnn _ ?_, hnn _ ?_⟩
    · rw [Complex.sub_re]; linarith
    · rw [Complex.sub_re, Complex.sub_re, Complex.one_re]; linarith
  have hS1 (z : ℂ) (hz : z ∈ S) := riemannXi_eq_zero_and_order_eq (hS z hz).1 (hS z hz).2
  have hS' : ∀ z ∈ S ∪ S.image (fun w => 1 - w), riemannXi z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hS1 z h).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      rw [riemannXi_one_sub]
      exact (hS1 w hw).1
  have hL : ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (s - z)).re =
      ∑ z ∈ S, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(hS1 z hz).2]
  have hR : (deriv riemannZeta s / riemannZeta s).re + (1 / (s - 1)).re +
      ((Complex.digamma (s / 2 + 1)).re - Real.log Real.pi) / 2 =
        (logDeriv riemannXi s).re := by
    rw [logDeriv_riemannXi_eq hs]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re]
  rw [hL, hR]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨Z, hSZ, hZ, hD⟩ := riemannXi_zero_sum_approx hs _ hS' hε
  rw [logDeriv_riemannXi_one_sub, sub_neg_eq_add, ← two_mul] at hD
  have hre := (Complex.abs_re_le_norm _).trans hD
  rw [Complex.sub_re] at hre
  have h2 : (2 * logDeriv riemannXi s).re = 2 * (logDeriv riemannXi s).re := by
    simp [Complex.mul_re]
  have hsum : (∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℂ) *
      (1 / (s - z) - 1 / (1 - s - z))).re =
        ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re +
          ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - (1 - z))).re := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : (1 : ℂ) / (1 - s - z) = -(1 / (s - (1 - z))) := by
      rw [show (1 : ℂ) - s - z = -(s - (1 - z)) by ring, div_neg]
    rw [h1, sub_neg_eq_add, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.add_re, mul_add]
  rw [h2, hsum] at hre
  have hA : ∑ z ∈ S, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re ≤
      ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset_left hSZ) fun z hz _ =>
      mul_nonneg (Nat.cast_nonneg _) (hpos z (hZ z hz)).1
  have hB : ∑ z ∈ S, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re ≤
      ∑ z ∈ Z, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - (1 - z))).re := by
    have hinj : Set.InjOn (fun w : ℂ => 1 - w) S := fun x _ y _ h => sub_right_inj.mp h
    calc ∑ z ∈ S, (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - z)).re
        = ∑ z ∈ S.image (fun w => 1 - w),
            (analyticOrderNatAt riemannXi z : ℝ) * (1 / (s - (1 - z))).re := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [analyticOrderNatAt_riemannXi_one_sub, sub_sub_cancel]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset_right hSZ)
          fun z hz _ => mul_nonneg (Nat.cast_nonneg _) (hpos z (hZ z hz)).2
  have habs := (abs_le.mp hre).1
  linarith

end MetaMathlibExt
