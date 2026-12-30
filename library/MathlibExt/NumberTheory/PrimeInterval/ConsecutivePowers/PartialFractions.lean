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
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskDerivative
import Mathlib.Analysis.Real.Pi.Bounds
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

open RiemannXi MathlibExt.NumberTheory.ShiftedZetaMoments

/-- For `re s > 0` and `s ≠ 1`, `ξ(s) = s (s - 1) / 2 · Γ_ℝ(s) · ζ(s)`, where
`Γ_ℝ(s) = π ^ (-s / 2) Γ(s / 2)`. -/
private lemma riemannXi_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * Complex.Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp

open Real in
private lemma xi_factor {s : ℂ} (hs : 1 < s.re) :
    riemannXi s = (s - 1) * (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [riemannXi_eq_mul_riemannZeta (by linarith) hs1, Complex.Gammaℝ_def,
    Complex.Gamma_add_one _ (by simp [hs0])]
  ring

/-- For `re s > 1`, the logarithmic derivative of `ξ` at `s` is
`ζ'(s)/ζ(s) + 1/(s - 1) + (ψ(s/2 + 1) - log π)/2`, where `ψ` is the digamma function. -/
public theorem logDeriv_riemannXi_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannXi s = deriv riemannZeta s / riemannZeta s + 1 / (s - 1) +
      (Complex.digamma (s / 2 + 1) - (Real.log Real.pi : ℂ)) / 2 := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hs' := sub_ne_zero.mpr hs1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp)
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
      (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz'
    exact xi_factor hz'
  rw [logDeriv_apply, (h.congr_of_eventuallyEq he).deriv, xi_factor hs, Complex.digamma_def,
    logDeriv_apply, Complex.ofReal_log Real.pi_pos.le]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  generalize Complex.Gamma (s / 2 + 1) = g at hg ⊢
  field_simp [hg]
  ring

/-- The functional equation `ξ(1 - s) = ξ(s)` gives `ξ'/ξ (1 - s) = -ξ'/ξ (s)`. -/
public theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv riemannXi (1 - s) = -logDeriv riemannXi s := by
  have hd := deriv_comp_const_sub riemannXi 1 s
  simp only [riemannXi_one_sub] at hd
  rw [logDeriv_apply, logDeriv_apply, riemannXi_one_sub, hd]
  ring

/-- A zero `z` of `ζ` with `re z > 0` is a zero of `ξ`, of the same order. -/
public theorem riemannXi_eq_zero_and_order_eq {z : ℂ} (hz : riemannZeta z = 0)
    (hre : 0 < z.re) :
    riemannXi z = 0 ∧ analyticOrderNatAt riemannXi z = analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hre
  have hloc : riemannXi =ᶠ[nhds z]
      (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) * riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre,
      isOpen_ne.mem_nhds hz1] with w hw hw1 using riemannXi_eq_mul_riemannZeta hw hw1
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hg : AnalyticAt ℂ (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) z := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt z).fun_inv (inv_ne_zero hG)
    simp only [inv_inv] at h
    fun_prop
  have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  have hg0 : (fun w => w * (w - 1) / 2 * Complex.Gammaℝ w) z ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) two_ne_zero) hG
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
    simpa [riemannXi_eq_mul_riemannZeta h0 hz1, hz0, sub_ne_zero.mpr hz1,
      Complex.Gammaℝ_ne_zero_of_re_pos h0] using hxi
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
  have hxi : riemannXi z =
      z / 2 * ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) * riemannZeta₁ z := by
    rw [riemannXi_eq_mul_riemannZeta (by linarith) hz1, riemannZeta₁_eq_sub_one_mul hz1,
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

/-- Dividing `ξ` by its zeros in the closed disc of radius `R` around `2`, each repeated
according to its order, leaves an entire function without zeros in that disc. -/
private theorem riemannXi_factor (R : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Set.univ ∧ (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) ∧
      ∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z := by
  have han : AnalyticOnNhd ℂ riemannXi Set.univ := fun z _ => differentiable_riemannXi.analyticAt z
  have h2 : analyticOrderAt riemannXi 2 ≠ ⊤ := by
    rw [(han 2 trivial).analyticOrderAt_eq_zero.mpr
      (riemannXi_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  obtain ⟨g, hg, hgZ, hfac⟩ := exists_remove_zeros (Z := Z) han fun ρ _ => ⟨trivial,
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2)
      (Set.mem_univ ρ) h2⟩
  refine ⟨g, hg, fun z hz hg0 => hgZ z ((hZ z).mpr ⟨hz, ?_⟩) hg0, hfac⟩
  rw [hfac z, hg0, mul_zero]

/-- If `g` is analytic and nonzero on the open disc of radius `r > 0` around `c`, and
`‖g z‖ ≤ exp M ‖g c‖` there with `M > 0`, then on the closed disc of radius `r / 4` around `c`
the logarithmic derivative of `g` is Lipschitz with constant `512 M / r²`. -/
private theorem norm_logDeriv_sub_le_of_growth {g : ℂ → ℂ} {c a b : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : 0 < M) (hg : AnalyticOnNhd ℂ g (Metric.ball c r)) (hne : ∀ z ∈ Metric.ball c r, g z ≠ 0)
    (hb : ∀ z ∈ Metric.ball c r, ‖g z‖ ≤ Real.exp M * ‖g c‖)
    (ha : a ∈ Metric.closedBall c (r / 4)) (hb' : b ∈ Metric.closedBall c (r / 4)) :
    ‖logDeriv g a - logDeriv g b‖ ≤ 512 * M / r ^ 2 * ‖a - b‖ := by
  have hd : DifferentiableOn ℂ (logDeriv g) (Metric.ball c r) := fun z hz =>
    ((hg z hz).deriv.div (hg z hz) (hne z hz)).differentiableAt.differentiableWithinAt
  refine (convex_closedBall c (r / 4)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun x hx => hd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith) hx))) (fun x hx => ?_) hb' ha
  have hsub : Metric.closedBall x (r / 4) ⊆ Metric.closedBall c (r - 2 * (r / 8)) :=
    Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.mp hx])
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r / 4)
    (hd.diffContOnCl_ball (hsub.trans (Metric.closedBall_subset_ball (by linarith)))) fun y hy =>
      norm_logDeriv_le_of_growth hr hM (by positivity : 0 < r / 8) hg.differentiableOn hne hb
        (hsub (Metric.sphere_subset_closedBall hy))).trans_eq ?_
  field_simp
  norm_num

/-- The analytic core. Let `ε > 0`. For all large `R`, if `Z` is the set of zeros of `ξ` in the
closed disc of radius `R` around `2`, and `ξ = (∏_{ρ ∈ Z} (z - ρ) ^ m(ρ)) g` with `m(ρ)` the order
of `ξ` at `ρ` and `g` entire and nonzero in that disc, then the logarithmic derivative of `g` takes
values within `ε` of each other at `s` and `1 - s`. -/
private theorem logDeriv_factor_diff_small (s : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (Z : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, z ∈ Z ↔ z ∈ Metric.closedBall (2 : ℂ) R ∧ riemannXi z = 0) →
      AnalyticOnNhd ℂ g Set.univ → (∀ z ∈ Metric.closedBall (2 : ℂ) R, g z ≠ 0) →
      (∀ z, riemannXi z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt riemannXi ρ) * g z) →
      ‖logDeriv g s - logDeriv g (1 - s)‖ ≤ ε := by
  obtain ⟨C, hC, hgrowth⟩ := riemannXi_growth
  have hxi2 : riemannXi 2 ≠ 0 := riemannXi_ne_zero_of_one_le_re (by norm_num)
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (512 * (C + 1))).mul_const
    ‖s - (1 - s)‖
  rw [mul_zero, zero_mul] at ht
  apply Filter.eventually_atTop.mp
  filter_upwards [ht.eventually_le_const hε, Filter.eventually_ge_atTop 3,
    Filter.eventually_ge_atTop |Real.log ‖riemannXi 2‖|, Filter.eventually_ge_atTop (4 * ‖s - 2‖),
    Filter.eventually_ge_atTop (4 * ‖1 - s - 2‖)] with R hRε hR hRξ ha hb Z g hZ hg hg0 hfac
  have hRpos : 0 < R := by linarith
  have hlog : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hRpos]
    linarith [Real.exp_one_lt_d9]
  have hM : 0 < (C + 1) * R * Real.log R := by positivity
  refine (norm_logDeriv_sub_le_of_growth hRpos hM (hg.mono (Set.subset_univ _))
    (fun z hz => hg0 z (Metric.ball_subset_closedBall hz)) (fun z hz => ?_)
    (a := s) (b := 1 - s) ?_ ?_).trans ((le_of_eq ?_).trans hRε)
  · have h := norm_quotient_le_of_factors hRpos (by linarith : R < 2 * R) hxi2
      (fun w hw => hgrowth R (by linarith) w (mem_sphere_iff_norm.mp hw).le)
      (fun a ha => ((hZ a).mp ha).1) (hg.mono (Set.subset_univ _)) hfac
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hz)
    rw [show R / (2 * R - R) = 1 by field_simp; ring, one_pow, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.exp_log (norm_pos_iff.mpr hxi2), ← Real.exp_sub, Real.exp_le_exp]
    nlinarith [neg_abs_le (Real.log ‖riemannXi 2‖)]
  · rw [mem_closedBall_iff_norm]; linarith
  · rw [mem_closedBall_iff_norm]; linarith
  · simp only [id]
    field_simp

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
  rw [logDeriv_remove_zeros hfac (hg s trivial).differentiableAt hs0,
    logDeriv_remove_zeros hfac (hg (1 - s) trivial).differentiableAt hs1]
  convert hR₀ R hR1 Z g hZ hg hg0 hfac using 2
  simp only [mul_sub, mul_one_div, Finset.sum_sub_distrib]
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
