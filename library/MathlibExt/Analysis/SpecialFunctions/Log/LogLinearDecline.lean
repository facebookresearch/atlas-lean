/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Half-life of a log-linear decline

A positive quantity $P(t)$, such as the parasite density of a patient at time $t \ge 0$ after
the start of antimalarial treatment, declines log-linearly after a lag phase ending at
$t_{\mathrm{lag}} \ge 0$ when $\log P(t) = c - k(t - t_{\mathrm{lag}})$ for
$t \ge t_{\mathrm{lag}}$, with rate constant $k > 0$. The time for $P$ to halve during that
phase is the half-life $t_{1/2} = \log 2 / k$ (`halfLife k`), whatever the starting density and
$t_{\mathrm{lag}}$.

## Main results

* `Real.halfLife_of_log_linear_decline`: under a log-linear decline, $P$ halves from any time
  $t \ge t_{\mathrm{lag}}$ exactly at $t + \log 2 / k$; a base-10 slope $-s$ gives
  $k = s \log 10$ and $t_{1/2} = \log_{10} 2 / s$; the time from a density $P_0$ to a level
  $P_{\mathrm{d}} \in (0, P_0)$ is $t_{1/2} \log_2(P_0/P_{\mathrm{d}})$, strictly increasing in
  $P_0$; and if $\log t_{1/2}$ is normally distributed with mean $\mu$, the geometric mean
  half-life is $e^{\mu}$.

## References

* A. P. Phyo, S. Nkhoma, K. Stepniewska, E. A. Ashley, S. Nair, R. McGready et al.,
  *Emergence of artemisinin-resistant malaria on the western border of Thailand: a longitudinal
  study*, The Lancet 379(9830) (2012), 1960–1966, Methods, "Statistical analysis" (the
  clearance half-life) and "Heritability" (a geometric mean half-life and the mean of the
  log-transformed half-lives).
* J. A. Flegg, P. J. Guerin, N. J. White and K. Stepniewska, *Standardizing the measurement of
  parasite clearance in falciparum malaria: the parasite clearance estimator*, Malaria Journal
  10 (2011), 339: the clearance half-life, which Phyo et al. take from it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

namespace Real

/-- **Parasite clearance half-life from log-linear decline.** Let $P(t) > 0$ for $t \ge 0$ (the
parasite density of a treated patient at time $t$ after the start of treatment), and let
$\log P(t) = c - k(t - t_{\mathrm{lag}})$ for $t \ge t_{\mathrm{lag}}$, after a lag phase ending
at $t_{\mathrm{lag}} \ge 0$, with clearance rate constant $k > 0$. Let
$t_{1/2} = \log 2 / k$ (`halfLife k`). Then:

1. for all $t, t' \ge t_{\mathrm{lag}}$, $P(t') = P(t)/2$ exactly when $t' = t + t_{1/2}$: the
   time for the density to halve during the log-linear phase is $t_{1/2}$, independently of
   the starting density $e^c$ and of $t_{\mathrm{lag}}$;
2. if the decline is also fitted on the base-10 scale with slope $-s$, $s > 0$, that is
   $\log_{10} P(t) = c' - s(t - t_{\mathrm{lag}})$ for $t \ge t_{\mathrm{lag}}$, then
   $k = s \log 10$ and $t_{1/2} = \log_{10} 2 / s$;
3. for $t \ge t_{\mathrm{lag}}$ and a detection limit $0 < P_{\mathrm{d}} < P_0 = P(t)$, the
   time to clear $P_0$ to $P_{\mathrm{d}}$, $t_{1/2} \log_2(P_0/P_{\mathrm{d}})$, is positive,
   and for $t' \ge t_{\mathrm{lag}}$, $P(t') = P_{\mathrm{d}}$ exactly when
   $t' = t + t_{1/2} \log_2(P_0/P_{\mathrm{d}})$;
4. for $P_{\mathrm{d}} > 0$, that clearance time is strictly increasing in
   $P_0 > P_{\mathrm{d}}$: it depends on the initial parasitaemia, while $t_{1/2}$ does not;
5. if the half-lives of a population have the law $\nu$, and $\log t_{1/2}$ is normally
   distributed with mean $\mu$ (the image of $\nu$ under $\log$ is the Gaussian law of mean
   $\mu$ and some variance $v$), then the geometric mean half-life
   $\exp \int \log t_{1/2} \, d\nu$ is $e^{\mu}$.

(Phyo, Nkhoma, Stepniewska, Ashley, Nair, McGready et al., *The Lancet* 379(9830) (2012),
1960–1966, Methods, "Statistical analysis" and "Heritability"; the half-life after Flegg, Guerin,
White and Stepniewska, *Malaria Journal* 10 (2011), 339.) -/
theorem halfLife_of_log_linear_decline {P : ℝ → ℝ} {c k tlag : ℝ}
    (hP : ∀ t, 0 ≤ t → 0 < P t) (htlag : 0 ≤ tlag) (hk : 0 < k)
    (hlog : ∀ t, tlag ≤ t → log (P t) = c - k * (t - tlag)) :
    (∀ t t', tlag ≤ t → tlag ≤ t' → (P t' = P t / 2 ↔ t' = t + halfLife k)) ∧
    (∀ c' s : ℝ, 0 < s → (∀ t, tlag ≤ t → logb 10 (P t) = c' - s * (t - tlag)) →
      k = s * log 10 ∧ halfLife k = logb 10 2 / s) ∧
    (∀ t, tlag ≤ t → ∀ Pd, 0 < Pd → Pd < P t →
      0 < halfLife k * logb 2 (P t / Pd) ∧
        ∀ t', tlag ≤ t' → (P t' = Pd ↔ t' = t + halfLife k * logb 2 (P t / Pd))) ∧
    (∀ Pd, 0 < Pd → StrictMonoOn (fun P₀ ↦ halfLife k * logb 2 (P₀ / Pd)) (Ioi Pd)) ∧
    (∀ (ν : Measure ℝ) (μ : ℝ) (v : ℝ≥0), ν.map log = gaussianReal μ v →
      exp (∫ x, log x ∂ν) = exp μ) := by
  have hpos (t : ℝ) (ht : tlag ≤ t) : 0 < P t := hP t (htlag.trans ht)
  have hhalf : halfLife k = log 2 / k := rfl
  have hl2 : 0 < log 2 := log_pos one_lt_two
  -- On the log-linear phase, `P t' = x` for `x > 0` exactly when `t'` is `log (P t / x) / k`
  -- after `t`.
  have hhit (t t' x : ℝ) (ht : tlag ≤ t) (ht' : tlag ≤ t') (hx : 0 < x) :
      P t' = x ↔ t' = t + log (P t / x) / k := by
    rw [← log_injOn_pos.eq_iff (hpos t' ht') hx, hlog t' ht', log_div (hpos t ht).ne' hx.ne',
      hlog t ht]
    constructor <;> intro h
    · field_simp
      linarith
    · rw [h]
      field_simp
      ring
  refine ⟨fun t t' ht ht' ↦ ?_, fun c' s _ h10 ↦ ?_, fun t ht Pd hPd hlt ↦ ⟨?_, fun t' ht' ↦ ?_⟩,
    fun Pd hPd ↦ ?_, fun ν μ v hν ↦ ?_⟩
  · rw [hhit t t' _ ht ht' (half_pos (hpos t ht)), div_div_cancel₀ (hpos t ht).ne', hhalf]
  · have hl10 : 0 < log 10 := log_pos (by norm_num)
    have hlin (t : ℝ) (ht : tlag ≤ t) : c - k * (t - tlag) = log 10 * (c' - s * (t - tlag)) := by
      rw [← hlog t ht, ← h10 t ht, logb, mul_div_cancel₀ _ hl10.ne']
    have h₀ := hlin tlag le_rfl
    have h₁ := hlin (tlag + 1) (by linarith)
    have hks : k = s * log 10 := by nlinarith
    refine ⟨hks, ?_⟩
    rw [hhalf, hks, logb, div_div, mul_comm]
  · have hgt : 1 < P t / Pd := (one_lt_div hPd).2 hlt
    exact mul_pos (div_pos hl2 hk) (logb_pos one_lt_two hgt)
  · rw [hhit t t' Pd ht ht' hPd, hhalf, logb, div_mul_div_comm, mul_comm (log 2),
      mul_div_mul_right _ _ hl2.ne']
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (logb_lt_logb one_lt_two (div_pos (hPd.trans hx) hPd)
      (div_lt_div_of_pos_right hxy hPd)) (div_pos hl2 hk)
  · rw [← integral_id_gaussianReal (μ := μ) (v := v), ← hν]
    exact congrArg exp (integral_map measurable_log.aemeasurable aestronglyMeasurable_id).symm

end Real
