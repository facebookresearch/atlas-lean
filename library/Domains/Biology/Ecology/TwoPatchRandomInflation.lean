/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TwoPatchPeriodicInflation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.Asymptotics.BoundedDeviationRatio

/-!
# Slow random switching in the two-patch model

In the two-patch model of `Domains.Biology.Ecology.TwoPatchPeriodicInflation`, with growth
rates `u(t) - ε` and `-u(t) - ε` and symmetric dispersal rate `m`, let the signal `u = ±1`
switch after random durations. For `0 ≤ ε ≤ 1`, `m > 0` and independent durations with a common
law on `[0, ∞)` with finite mean and no atom at `0`, Benaïm, Lobry, Sari and Strickler show that
both densities then have an almost sure growth rate, for positive initial densities (their
Proposition 2.12; not proved here, stated as wanted for `0 < ε < 1` in
`WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted`). They express it through the
log-ratio `V = (1/2) log (x₁ / x₂)`, which for `m ≥ 0` follows `V' = u - m sinh (2V)` along a
phase with signal `u` (`logRatioFlow`): the rate is the average of `m (cosh (2V) - 1)` over the
phases, minus `ε` (`randomSwitchingRate`, their equation (42)), with the stationary law of `V` at
the starts of the phases with `u = 1`.

For `m > 0`, the module proves their Proposition 2.13: if the durations have probability laws
`μ_T` on `[0, ∞)` with finite mean `T`, then
`randomSwitchingRate ε m μ_T ν_T → √(1 + m²) - m - ε` as `T → ∞`, for any probability laws
`ν_T` of the log-ratio on `[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`, the stationary laws of
the source included; so for `m < (1 - ε²) / (2ε)` the rate is positive once the mean duration
is long enough.

## Main definitions

* `logRatioFlow m u s v`: the log-ratio after a time `s` along one phase, from `V = v`.
* `randomSwitchingRate ε m μ ν`: the average of equation (42), for durations of law `μ` and a
  log-ratio of law `ν` at the starts of the phases with `u = 1`. For `m > 0`, durations of a law
  `μ` on `[0, ∞)` with finite mean and `μ {0} = 0`, and `ν` the stationary law, Benaïm, Lobry,
  Sari and Strickler show that it is the almost sure growth rate (their Proposition 2.12; not
  proved here).

## Main results

* `tendsto_randomSwitchingRate_atTop`: for `m > 0`, durations of laws `μ_T` on `[0, ∞)` with
  mean `T` and laws `ν_T` on `[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`, the rate tends to
  `√(1 + m²) - m - ε` as `T → ∞`, and it is eventually positive when `m < (1 - ε²) / (2ε)`.

## Implementation notes

For `m > 0` and `u = ±1`, the log-ratio contracts toward the equilibrium `u a`, with
`a = (1/2) arsinh (1/m)`: `|V(r) - u a| ≤ e^{-2mr} |V(0) - u a|` for `r ≥ 0`, since
`x ↦ sinh (2x) - 2x` is increasing. Hence `∫₀ˢ m (cosh (2V(r)) - 1) dr` differs from
`(√(1 + m²) - m) s` by a constant that depends only on `m` and on a bound for `|V(0) - u a|`, and
both terms of the rate are within a constant of `(√(1 + m²) - m) T` under the hypotheses of
`tendsto_randomSwitchingRate_atTop`.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2.4,
  equation (42) and Propositions 2.12 and 2.13.
-/

@[expose] public section

namespace Domains.Biology.Ecology.TwoPatchRandomInflation

open MeasureTheory Filter Topology Set Real
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (phaseFlow hasDerivAt_phaseFlow
  smul_le_phaseFlow)

/-- **Log-ratio along one phase of the two-patch model.** For reals `m`, `u`, `s` and `v`,
`logRatioFlow m u s v = (1/2) log (y₁ / y₂)` for `(y₁, y₂) = phaseFlow 0 m u s (eᵛ, e⁻ᵛ)`, with
`x / 0` read as `0`, `log x` read as `log |x|` for `x < 0`, and `log 0` read as `0`.

Benaïm, Lobry, Sari and Strickler use the variables `U = (1/2) log (x₁ x₂)` and
`V = (1/2) log (x₁ / x₂)` (their equation (9)) and write, for `m ≥ 0`, `φ⁺_s(v)` and `φ⁻_s(v)`
for the solutions at time `s ≥ 0` of `V' = 1 - m sinh (2V)` and of `V' = -1 - m sinh (2V)` from
`V(0) = v` (their equations (18) and (19)).

Source: Benaïm, Lobry, Sari and Strickler (2023), Sections 2.2 and 2.3.2. -/
noncomputable def logRatioFlow (m u s v : ℝ) : ℝ :=
  Real.log ((phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).1 /
    (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).2) / 2

/-- **Rate functional of the two-patch model with random switching times.** For reals `ε`, `m`
and measures `μ`, `ν` on `ℝ`, let `φᵘ = logRatioFlow m u`, let `ν⁺` be the image of `ν ⊗ μ` under
`(v, s) ↦ φ⁺_s(v)`, and let `g u w s = ∫₀ˢ m (cosh (2 φᵘ_r(w)) - 1) dr`. Then
`randomSwitchingRate ε m μ ν = (∫∫ g 1 v s dμ(s) dν(v) + ∫∫ g (-1) w s dμ(s) dν⁺(w)) /
(2 ∫ s dμ(s)) - ε`, with Bochner integrals (the integral of a non-integrable function read as
`0`) and `x / 0` read as `0`.

Benaïm, Lobry, Sari and Strickler define this rate, `Δ(ε, m, μ)`, the almost sure growth rate
of their Proposition 2.12, for `m > 0`, for `μ` the law of the durations, a law on `[0, ∞)` with
finite mean and `μ {0} = 0`, for `ν` the law of `V∞⁻` and for `ν⁺` that of `V∞⁺` (their
Lemma 2.11 and equation (42)).

Source: Benaïm, Lobry, Sari and Strickler (2023), equation (42) and Proposition 2.12. -/
noncomputable def randomSwitchingRate (ε m : ℝ) (μ ν : Measure ℝ) : ℝ :=
  ((∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m 1 r v) - 1)) ∂μ ∂ν) +
      (∫ w, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m (-1) r w) - 1)) ∂μ
        ∂((ν.prod μ).map fun p => logRatioFlow m 1 p.2 p.1))) /
    (2 * ∫ s, s ∂μ) - ε

/-! ### The log-ratio along one phase -/

private lemma phase_pos {m u s : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (hs : 0 ≤ s) (v : ℝ) :
    0 < (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).1 ∧
      0 < (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).2 := by
  have hx : (0 : ℝ × ℝ) ≤ (Real.exp v, Real.exp (-v)) :=
    Prod.le_def.2 ⟨(Real.exp_pos v).le, (Real.exp_pos _).le⟩
  have h := Prod.le_def.1 (smul_le_phaseFlow (ε := 0) hm hu hs hx)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  exact ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h.1,
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h.2⟩

private lemma logRatioFlow_zero (m u v : ℝ) : logRatioFlow m u 0 v = v := by
  simp only [logRatioFlow, phaseFlow, mul_zero, Real.exp_zero, Real.cosh_zero, Real.sinh_zero,
    zero_div, zero_mul, add_zero, one_mul]
  rw [← Real.exp_sub, Real.log_exp]
  ring

-- For `m ≥ 0`, `u² = 1` and `s ≥ 0`, the log-ratio solves `V' = u - m sinh (2V)`.
private lemma hasDerivAt_logRatioFlow {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun s => logRatioFlow m u s v) (u - m * Real.sinh (2 * logRatioFlow m u s v))
      s := by
  set x₀ : ℝ × ℝ := (Real.exp v, Real.exp (-v)) with hx₀
  have hy := hasDerivAt_phaseFlow 0 m hu x₀ s
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := phaseFlow 0 m u s x₀)).comp_hasDerivAt s hy
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := phaseFlow 0 m u s x₀)).comp_hasDerivAt s hy
  obtain ⟨p1, p2⟩ := phase_pos hm hu hs v
  have hL := ((h1.div h2 p2.ne').log (div_pos p1 p2).ne').div_const 2
  change HasDerivAt (fun s => Real.log ((Prod.fst ∘ fun s => phaseFlow 0 m u s x₀) s /
    (Prod.snd ∘ fun s => phaseFlow 0 m u s x₀) s) / 2) _ s
  convert hL using 1
  simp only [Function.comp_apply, Pi.div_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  set y₁ := (phaseFlow 0 m u s x₀).1
  set y₂ := (phaseFlow 0 m u s x₀).2
  have hlog : 2 * logRatioFlow m u s v = Real.log (y₁ / y₂) := by
    simp only [logRatioFlow, y₁, y₂, hx₀]
    ring
  rw [hlog, Real.sinh_log (div_pos p1 p2)]
  field_simp
  ring

-- With `a = (1/2) arsinh (1/m)` and `u = ±1`, `m sinh (2 u a) = u` for `m > 0`.
private lemma m_sinh_equilibrium {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) :
    m * Real.sinh (2 * (u * (Real.arsinh (1 / m) / 2))) = u := by
  have h2 : 2 * (u * (Real.arsinh (1 / m) / 2)) = u * Real.arsinh (1 / m) := by ring
  rw [h2]
  rcases sq_eq_one_iff.1 hu with rfl | rfl
  · rw [one_mul, Real.sinh_arsinh]
    field_simp
  · rw [neg_one_mul, Real.sinh_neg, Real.sinh_arsinh]
    field_simp

-- With `a = (1/2) arsinh (1/m)` and `u = ±1`, `m (cosh (2 u a) - 1) = √(1 + m²) - m` for `m > 0`.
private lemma cosh_equilibrium {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) :
    m * (Real.cosh (2 * (u * (Real.arsinh (1 / m) / 2))) - 1) = √(1 + m ^ 2) - m := by
  have h2 : 2 * (u * (Real.arsinh (1 / m) / 2)) = u * Real.arsinh (1 / m) := by ring
  have hc : Real.cosh (u * Real.arsinh (1 / m)) = √(1 + (1 / m) ^ 2) := by
    rcases sq_eq_one_iff.1 hu with rfl | rfl
    · rw [one_mul, Real.cosh_arsinh]
    · rw [neg_one_mul, Real.cosh_neg, Real.cosh_arsinh]
  have hs : √(1 + m ^ 2) = m * √(1 + (1 / m) ^ 2) := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    congr 1
    field_simp
    ring
  rw [h2, hc, hs]
  ring

-- For `m > 0` and `u² = 1`, the log-ratio contracts toward the equilibrium `u a` at rate `2m`,
-- for times `r ≥ 0`.
private lemma abs_logRatioFlow_sub_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) (v : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    |logRatioFlow m u r v - u * (Real.arsinh (1 / m) / 2)| ≤
      Real.exp (-(2 * m * r)) * |v - u * (Real.arsinh (1 / m) / 2)| := by
  set V := u * (Real.arsinh (1 / m) / 2) with hV
  have hGd : ∀ r, 0 ≤ r → HasDerivAt
      (fun r => (logRatioFlow m u r v - V) ^ 2 * Real.exp (4 * m * r))
      (2 * (logRatioFlow m u r v - V) * (u - m * Real.sinh (2 * logRatioFlow m u r v)) *
          Real.exp (4 * m * r) +
        (logRatioFlow m u r v - V) ^ 2 * (Real.exp (4 * m * r) * (4 * m))) r := by
    intro r hr
    have h1 := ((hasDerivAt_logRatioFlow hm.le hu v hr).sub_const V).pow 2
    have h2 := ((hasDerivAt_id' r).const_mul (4 * m)).exp
    convert h1.mul h2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  have hanti : AntitoneOn (fun r => (logRatioFlow m u r v - V) ^ 2 * Real.exp (4 * m * r))
      (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun r hr => (hGd r hr).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hGd r (le_of_lt hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hGd r (le_of_lt hr)).deriv]
      have heq : u = m * Real.sinh (2 * V) := (m_sinh_equilibrium hm hu).symm
      set φ := logRatioFlow m u r v
      have hmono : 0 ≤ (φ - V) *
          ((Real.sinh (2 * φ) - 2 * φ) - (Real.sinh (2 * V) - 2 * V)) := by
        rcases le_total V φ with h | h
        · have := Real.sinh_sub_id_strictMono.monotone (show 2 * V ≤ 2 * φ by linarith)
          exact mul_nonneg (by linarith) (by linarith)
        · have := Real.sinh_sub_id_strictMono.monotone (show 2 * φ ≤ 2 * V by linarith)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have he := Real.exp_pos (4 * m * r)
      have hval : 2 * (φ - V) * (u - m * Real.sinh (2 * φ)) * Real.exp (4 * m * r) +
          (φ - V) ^ 2 * (Real.exp (4 * m * r) * (4 * m)) =
          -(2 * (m * Real.exp (4 * m * r)) * ((φ - V) *
            ((Real.sinh (2 * φ) - 2 * φ) - (Real.sinh (2 * V) - 2 * V)))) := by
        rw [heq]
        ring
      rw [hval]
      have := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hm.le he.le)) hmono
      linarith
  have hle := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  simp only [logRatioFlow_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hsq : (logRatioFlow m u r v - V) ^ 2 ≤
      (Real.exp (-(2 * m * r)) * |v - V|) ^ 2 := by
    have he : Real.exp (-(2 * m * r)) ^ 2 * Real.exp (4 * m * r) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [mul_pow, sq_abs]
    calc (logRatioFlow m u r v - V) ^ 2
        = (logRatioFlow m u r v - V) ^ 2 * Real.exp (4 * m * r) *
            Real.exp (-(2 * m * r)) ^ 2 := by
          rw [mul_assoc, mul_comm (Real.exp (4 * m * r)), he, mul_one]
      _ ≤ (v - V) ^ 2 * Real.exp (-(2 * m * r)) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-! ### The phase integrals -/

-- For `|x - V| ≤ D`, `|cosh (2x) - cosh (2V)| ≤ 2 sinh (2 (|V| + D)) |x - V|`.
private lemma abs_cosh_two_mul_sub_le {x V D : ℝ} (hx : |x - V| ≤ D) :
    |Real.cosh (2 * x) - Real.cosh (2 * V)| ≤ 2 * Real.sinh (2 * (|V| + D)) * |x - V| := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hx
  have hxs : x ∈ Icc (V - D) (V + D) := by
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hVs : V ∈ Icc (V - D) (V + D) := ⟨by linarith, by linarith⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => Real.cosh (2 * y)) (f' := fun y => Real.sinh (2 * y) * 2)
    (s := Icc (V - D) (V + D)) (C := 2 * Real.sinh (2 * (|V| + D)))
    (fun y _ => by
      simpa using (((hasDerivAt_id' y).const_mul 2).cosh).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, Real.abs_sinh, abs_two, mul_comm]
      gcongr
      rw [abs_mul, abs_two]
      have : |y| ≤ |V| + D := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le V, le_abs_self V, hy.1, hy.2]
      exact Real.sinh_le_sinh.2 (by linarith))
    (convex_Icc _ _) hVs hxs
  simpa [Real.norm_eq_abs] using key

-- For `m > 0`, `u² = 1`, `|v - u a| ≤ D` and `s ≥ 0`, the phase integral of `m (cosh (2V) - 1)`
-- over `[0, s]` is within `sinh (2 (|u a| + D)) D` of `(√(1 + m²) - m) s`.
private lemma abs_phaseIntegral_sub_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) {v D : ℝ}
    (hv : |v - u * (Real.arsinh (1 / m) / 2)| ≤ D) {s : ℝ} (hs : 0 ≤ s) :
    |(∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1)) -
        (√(1 + m ^ 2) - m) * s| ≤
      Real.sinh (2 * (|u * (Real.arsinh (1 / m) / 2)| + D)) * D := by
  set V := u * (Real.arsinh (1 / m) / 2) with hV
  set c := √(1 + m ^ 2) - m with hc
  set B := m * (2 * Real.sinh (2 * (|V| + D))) * D with hB
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hv
  have hS : 0 ≤ Real.sinh (2 * (|V| + D)) := Real.sinh_nonneg_iff.2 (by positivity)
  have hcont : ContinuousOn (fun r => m * (Real.cosh (2 * logRatioFlow m u r v) - 1))
      (uIcc 0 s) := by
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact (((((hasDerivAt_logRatioFlow hm.le hu v hr.1).const_mul 2).cosh).sub_const 1).const_mul
      m).continuousAt.continuousWithinAt
  have hint := hcont.intervalIntegrable (μ := volume)
  have hsplit : (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1)) - c * s =
      ∫ r in (0 : ℝ)..s, (m * (Real.cosh (2 * logRatioFlow m u r v) - 1) - c) := by
    rw [intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm s]
  have hbound : ∀ r ∈ Ioc (0 : ℝ) s,
      ‖m * (Real.cosh (2 * logRatioFlow m u r v) - 1) - c‖ ≤ B * Real.exp ((-(2 * m)) * r) := by
    intro r hr
    have hcon := abs_logRatioFlow_sub_le hm hu v hr.1.le
    have he1 : Real.exp (-(2 * m * r)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hr.1])
    have hclose : |logRatioFlow m u r v - V| ≤ D :=
      hcon.trans ((mul_le_mul he1 hv (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
    have hcosh := abs_cosh_two_mul_sub_le hclose
    rw [Real.norm_eq_abs, hc, ← cosh_equilibrium hm hu]
    calc |m * (Real.cosh (2 * logRatioFlow m u r v) - 1) - m * (Real.cosh (2 * V) - 1)|
        = m * |Real.cosh (2 * logRatioFlow m u r v) - Real.cosh (2 * V)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hm]
          ring_nf
      _ ≤ m * (2 * Real.sinh (2 * (|V| + D)) * |logRatioFlow m u r v - V|) :=
          mul_le_mul_of_nonneg_left hcosh hm.le
      _ ≤ m * (2 * Real.sinh (2 * (|V| + D)) * (Real.exp (-(2 * m * r)) * D)) := by
          gcongr
          exact hcon.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
      _ = B * Real.exp ((-(2 * m)) * r) := by
          rw [hB]
          ring_nf
  have hexpint : IntervalIntegrable (fun r => B * Real.exp ((-(2 * m)) * r)) volume 0 s :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hs
    (Eventually.of_forall fun r hr => hbound r hr) hexpint
  have hcalc : ∫ r in (0 : ℝ)..s, B * Real.exp ((-(2 * m)) * r) =
      B * ((1 - Real.exp (-(2 * m * s))) / (2 * m)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun r => Real.exp r) (by linarith : -(2 * m) ≠ 0),
      integral_exp, smul_eq_mul]
    congr 1
    rw [mul_zero, Real.exp_zero]
    field_simp
    ring_nf
  rw [hsplit, ← Real.norm_eq_abs]
  refine hle.trans ?_
  rw [hcalc]
  have he : 0 < Real.exp (-(2 * m * s)) := Real.exp_pos _
  calc B * ((1 - Real.exp (-(2 * m * s))) / (2 * m))
      ≤ B * (1 / (2 * m)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = Real.sinh (2 * (|V| + D)) * D := by
        rw [hB]
        field_simp

/-! ### Measurability -/

-- With the time clamped at `0`, the log-ratio is jointly continuous for `m ≥ 0` and `u² = 1`.
private lemma continuous_logRatioFlow_max {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) :
    Continuous fun p : ℝ × ℝ => logRatioFlow m u (max p.1 0) p.2 := by
  have hy : Continuous fun p : ℝ × ℝ =>
      phaseFlow 0 m u (max p.1 0) (Real.exp p.2, Real.exp (-p.2)) := by
    unfold phaseFlow
    fun_prop
  have hpos := fun p : ℝ × ℝ => phase_pos hm hu (le_max_right p.1 0) p.2
  unfold logRatioFlow
  exact ((hy.fst.div hy.snd fun p => (hpos p).2.ne').log
    fun p => (div_pos (hpos p).1 (hpos p).2).ne').div_const 2

-- The clamped phase integral; for `m ≥ 0` and `u² = 1` it is jointly continuous in the initial
-- log-ratio and the duration.
private noncomputable def clampedIntegral (m u : ℝ) (v s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u (max r 0) v) - 1)

private lemma continuous_clampedIntegral {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) :
    Continuous fun p : ℝ × ℝ => clampedIntegral m u p.1 p.2 := by
  have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) =>
      m * (Real.cosh (2 * logRatioFlow m u (max r 0) p.1) - 1)) := by
    have := continuous_logRatioFlow_max hm hu
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => logRatioFlow m u (max q.2 0) q.1.1 :=
      this.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul h2)).sub
      continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd

private lemma clampedIntegral_eq {m u : ℝ} (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    clampedIntegral m u v s =
      ∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1) := by
  unfold clampedIntegral
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs] at hr
  simp only [max_eq_left hr.1]

/-! ### Averages -/

private lemma abs_integral_sub_le_of_ae {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} {c K : ℝ} (hf : AEStronglyMeasurable f ρ)
    (h : ∀ᵐ x ∂ρ, |f x - c| ≤ K) : |∫ x, f x ∂ρ - c| ≤ K := by
  have hg : Integrable (fun x => f x - c) ρ :=
    Integrable.of_bound (hf.sub aestronglyMeasurable_const) K
      (h.mono fun x hx => by rwa [Real.norm_eq_abs])
  have hfi : Integrable f ρ :=
    (hg.add (integrable_const c)).congr (Eventually.of_forall fun x => by simp)
  have heq : ∫ x, f x ∂ρ - c = ∫ x, (f x - c) ∂ρ := by
    rw [integral_sub hfi (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∫ x, (f x - c) ∂ρ‖ ≤ K * ρ.real univ :=
        norm_integral_le_of_norm_le_const (h.mono fun x hx => by rwa [Real.norm_eq_abs])
    _ = K := by rw [probReal_univ, mul_one]

-- For `m > 0`, `u² = 1`, durations of a law `μ` on `[0, ∞)` with finite mean, and a law `ρ` of
-- the initial log-ratio within `D` of `u a`, the averaged phase integral is within
-- `sinh (2 (|u a| + D)) D` of `(√(1 + m²) - m)` times the mean duration.
private lemma abs_term_sub_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) {μ ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (hμ0 : ∀ᵐ s ∂μ, 0 ≤ s)
    (hint : Integrable (fun s => s) μ) {D : ℝ}
    (hρ : ∀ᵐ v ∂ρ, |v - u * (Real.arsinh (1 / m) / 2)| ≤ D) :
    |(∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1)) ∂μ ∂ρ) -
        (√(1 + m ^ 2) - m) * ∫ s, s ∂μ| ≤
      Real.sinh (2 * (|u * (Real.arsinh (1 / m) / 2)| + D)) * D := by
  set c := √(1 + m ^ 2) - m
  set K := Real.sinh (2 * (|u * (Real.arsinh (1 / m) / 2)| + D)) * D
  have hcont := continuous_clampedIntegral hm.le hu
  -- the inner integrals agree with the clamped ones
  have hinner : ∀ v, (∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1))
      ∂μ) = ∫ s, clampedIntegral m u v s ∂μ :=
    fun v => integral_congr_ae (hμ0.mono fun s hs => (clampedIntegral_eq v hs).symm)
  simp_rw [hinner]
  -- each inner average is within `K` of `c` times the mean
  have hin : ∀ v, |v - u * (Real.arsinh (1 / m) / 2)| ≤ D →
      |∫ s, clampedIntegral m u v s ∂μ - c * ∫ s, s ∂μ| ≤ K := by
    intro v hv
    have hmeas : AEStronglyMeasurable (fun s => clampedIntegral m u v s - c * s) μ :=
      ((hcont.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hb : ∀ᵐ s ∂μ, |(clampedIntegral m u v s - c * s) - 0| ≤ K :=
      hμ0.mono fun s hs => by
        rw [sub_zero, clampedIntegral_eq v hs]
        exact abs_phaseIntegral_sub_le hm hu hv hs
    have h0 := abs_integral_sub_le_of_ae hmeas hb
    have hgi : Integrable (fun s => clampedIntegral m u v s - c * s) μ :=
      Integrable.of_bound hmeas K (hb.mono fun s hs => by rwa [sub_zero, ← Real.norm_eq_abs] at hs)
    have heq : ∫ s, clampedIntegral m u v s ∂μ =
        (∫ s, (clampedIntegral m u v s - c * s) ∂μ) + c * ∫ s, s ∂μ := by
      rw [← integral_const_mul, ← integral_add hgi (hint.const_mul c)]
      congr 1
      funext s
      ring
    rw [heq, add_sub_cancel_right]
    simpa using h0
  have hmeas : AEStronglyMeasurable (fun v => ∫ s, clampedIntegral m u v s ∂μ) ρ :=
    (StronglyMeasurable.integral_prod_right (f := fun v s => clampedIntegral m u v s)
      hcont.stronglyMeasurable).aestronglyMeasurable
  exact abs_integral_sub_le_of_ae hmeas (hρ.mono fun v hv => hin v hv)

/-! ### Slow switching -/

/-- **Slow random switching recovers the frozen growth rate of the two-patch model.** Let `ε` be
real and `m > 0`, and let `a = (1/2) arsinh (1/m)`. For every family of probability measures
`μ_T` (`T > 0`) on `ℝ` with `μ_T((-∞, 0)) = 0`, finite mean and mean `T`, and every family of
probability measures `ν_T` on `ℝ` with `ν_T(ℝ \ [-a, a]) = 0`,
`randomSwitchingRate ε m μ_T ν_T → √(1 + m²) - m - ε` as `T → ∞`; and if
`m < (1 - ε²) / (2ε)` (with `x / 0` read as `0`), then `randomSwitchingRate ε m μ_T ν_T > 0`
for all large `T`.

Benaïm, Lobry, Sari and Strickler state this for `0 ≤ ε ≤ 1` (their model's range, Section
2.3.1), for laws `μ_T` on `[0, ∞)` with mean `T` and `μ_T {0} = 0`, and for `ν_T` the law of
`V∞⁻` (Lemma 2.11), the stationary law of Appendix H, which lies in `[-a, a]` (their
Proposition 2.13).

Source: Benaïm, Lobry, Sari and Strickler (2023), Proposition 2.13 and its proof. -/
theorem tendsto_randomSwitchingRate_atTop {ε m : ℝ} (hm : 0 < m) {μ ν : ℝ → Measure ℝ}
    (hμ : ∀ T, 0 < T → IsProbabilityMeasure (μ T) ∧ μ T (Iio 0) = 0 ∧
      Integrable (fun s => s) (μ T) ∧ ∫ s, s ∂(μ T) = T)
    (hν : ∀ T, 0 < T → IsProbabilityMeasure (ν T) ∧
      ν T (Icc (-(Real.arsinh (1 / m) / 2)) (Real.arsinh (1 / m) / 2))ᶜ = 0) :
    Tendsto (fun T => randomSwitchingRate ε m (μ T) (ν T)) atTop (𝓝 (√(1 + m ^ 2) - m - ε)) ∧
      (m < (1 - ε ^ 2) / (2 * ε) → ∀ᶠ T in atTop, 0 < randomSwitchingRate ε m (μ T) (ν T)) := by
  set a := Real.arsinh (1 / m) / 2 with ha
  set c := √(1 + m ^ 2) - m with hc
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact div_nonneg (Real.arsinh_nonneg_iff.2 (by positivity)) zero_le_two
  set K := Real.sinh (2 * (|1 * a| + 2 * a)) * (2 * a) +
    Real.sinh (2 * (|(-1) * a| + 4 * a)) * (4 * a) with hK
  -- the two terms of the rate, each within a constant of `c T`
  have key : ∀ T, 0 < T →
      |((∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m 1 r v) - 1))
            ∂(μ T) ∂(ν T)) +
          (∫ w, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m (-1) r w) - 1))
            ∂(μ T) ∂(((ν T).prod (μ T)).map fun p => logRatioFlow m 1 p.2 p.1))) -
        c * (2 * T)| ≤ K := by
    intro T hT
    obtain ⟨hμp, hμ0, hint, hmean⟩ := hμ T hT
    obtain ⟨hνp, hνI⟩ := hν T hT
    have hμae : ∀ᵐ s ∂(μ T), 0 ≤ s :=
      ae_iff.2 (by simp only [not_le]; exact hμ0)
    have hνae : ∀ᵐ v ∂(ν T), v ∈ Icc (-a) a := ae_iff.2 hνI
    -- first term: `ν` within `2a` of `a`
    have h1 := abs_term_sub_le (u := 1) hm (by norm_num) hμae hint (D := 2 * a)
      (hνae.mono fun v hv => by
        rw [one_mul, abs_le]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    -- second term: `ν⁺` within `4a` of `-a`
    have hmeas : Measurable fun p : ℝ × ℝ => logRatioFlow m 1 p.2 p.1 := by
      unfold logRatioFlow phaseFlow
      fun_prop
    have hprod : ∀ᵐ p ∂((ν T).prod (μ T)), p.1 ∈ Icc (-a) a ∧ 0 ≤ p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae hνae).and
        (Measure.quasiMeasurePreserving_snd.ae hμae)
    have hplus : ∀ᵐ w ∂(((ν T).prod (μ T)).map fun p => logRatioFlow m 1 p.2 p.1),
        |w - (-1) * a| ≤ 4 * a := by
      rw [ae_map_iff hmeas.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
      refine hprod.mono fun p hp => ?_
      have hcon := abs_logRatioFlow_sub_le (u := 1) hm (by norm_num) p.1 hp.2
      have he1 : Real.exp (-(2 * m * p.2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hp.2])
      have hv : |p.1 - 1 * a| ≤ 2 * a := by
        rw [one_mul, abs_le]
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h2 : |logRatioFlow m 1 p.2 p.1 - 1 * a| ≤ 2 * a :=
        hcon.trans ((mul_le_mul he1 hv (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
      rw [one_mul] at h2
      rw [abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
    have h2 := abs_term_sub_le (u := -1) hm (by norm_num) hμae hint (D := 4 * a) hplus
    rw [hmean] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlim : Tendsto (fun T =>
      ((∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m 1 r v) - 1))
            ∂(μ T) ∂(ν T)) +
          (∫ w, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m (-1) r w) - 1))
            ∂(μ T) ∂(((ν T).prod (μ T)).map fun p => logRatioFlow m 1 p.2 p.1))) /
        (2 * T)) atTop (𝓝 c) :=
    MathlibExt.Asymptotics.tendsto_div_of_abs_sub_mul_le (C := K)
      (tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop two_pos))
      ((eventually_gt_atTop 0).mono key)
  have htend : Tendsto (fun T => randomSwitchingRate ε m (μ T) (ν T)) atTop (𝓝 (c - ε)) := by
    refine (hlim.sub_const ε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [randomSwitchingRate, (hμ T hT).2.2.2]
  refine ⟨htend, fun hmε => ?_⟩
  have hpos : 0 < c - ε := by
    have hcpos : 0 < c := by
      rw [hc, sub_pos]
      exact (Real.lt_sqrt hm.le).2 (by linarith [sq_nonneg m])
    rcases le_or_gt ε 0 with hε | hε
    · linarith
    · have h1 : 2 * ε * m < 1 - ε ^ 2 := by
        rw [lt_div_iff₀ (by positivity)] at hmε
        linarith
      have h2 : m + ε < √(1 + m ^ 2) := by
        rw [show m + ε = √((m + ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rw [hc]
      linarith
  exact htend.eventually (lt_mem_nhds hpos)

end Domains.Biology.Ecology.TwoPatchRandomInflation
