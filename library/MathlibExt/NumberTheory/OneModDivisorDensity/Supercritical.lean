/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.PrimeScales
import MathlibExt.NumberTheory.OneModDivisorDensity.CutoffScales
import MathlibExt.NumberTheory.OneModDivisorDensity.Periodic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Density one above the critical exponent

Two distinct powers below the prescribed exponent separate the small-prime and top-prime
cutoffs. The exponential estimates for both prime counts and for missing classes then vanish.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Real Filter Finset OneModDivisorDensityErdosProblem697Wanted
open scoped Topology

private theorem scales_fit {γ β α : ℝ} (hg : 0 < γ) (hgb : γ < β) (hba : β < α) :
    ∀ᶠ m : ℕ in atTop, let Y := exp ((m : ℝ) ^ γ); let Z := exp ((m : ℝ) ^ β)
      (m : ℝ) ^ 4 ≤ Y ∧ Y ≤ Z ∧ Z ≤ exp ((m : ℝ) ^ α) ∧ Z * Y ^ (5 * γ * log m) < exp
        ((m : ℝ) ^ α) := by
  filter_upwards [logpow_eventually_lt 4 1 hg, logpow_eventually_lt (5 * γ) 1 (sub_pos.mpr hgb),
    logpow_eventually_lt 2 0 (sub_pos.mpr hba), eventually_ge_atTop (2 : ℕ)] with m h4 hv h2 hm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans hm1
  simp only [pow_one, pow_zero, mul_one] at h4 hv h2
  refine ⟨(log_le_iff_le_exp (pow_pos hm0 _)).mp (by simpa [log_pow] using h4.le),
    exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hm1.le hgb.le),
    exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hm1.le hba.le), ?_⟩
  rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_add, exp_lt_exp]
  have hv' := mul_lt_mul_of_pos_right hv (rpow_pos_of_pos hm0 γ)
  have h2' := mul_lt_mul_of_pos_right h2 (rpow_pos_of_pos hm0 β)
  rw [← rpow_add hm0, sub_add_cancel] at hv' h2'
  linarith

private theorem spectral_decay_bound {m : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m)
    {a γ β : ℝ} (hgb : γ < β) :
    4 * m.totient * exp 10 * (2 + log m) *
      (1 + log (log (exp ((m : ℝ) ^ β)) / log (exp ((m : ℝ) ^ γ)))) / exp ((a * log m) * log 2) ≤
      (12 * exp 10 * (1 + (β - γ))) * log m ^ 2 * exp (-(a * log 2 - 1) * log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl0 := zero_lt_one.trans_le hl
  rw [log_exp, log_exp, log_div (rpow_pos_of_pos hm0 β).ne' (rpow_pos_of_pos hm0 γ).ne',
    log_rpow hm0, log_rpow hm0, ← sub_mul]
  have hp : (m.totient : ℝ) ≤ m := Nat.cast_le.mpr (Nat.totient_le m)
  have h1 : 2 + log m ≤ 3 * log m := by linarith
  have h2 : 1 + (β - γ) * log m ≤ (1 + (β - γ)) * log m := by linarith
  have hb : 4 * m.totient * exp 10 * (2 + log m) * (1 + (β - γ) * log m) ≤
      4 * (m : ℝ) * exp 10 * (3 * log m) * ((1 + (β - γ)) * log m) := by
    gcongr
  apply (div_le_div_of_nonneg_right hb (exp_pos _).le).trans_eq
  rw [show -(a * log 2 - 1) * log m = log m + -((a * log m) * log 2) by ring, exp_add, exp_neg,
    exp_log hm0]
  ring

private theorem decay {b : ℝ} (hb : 0 < b) : Tendsto (fun m : ℕ ↦
    exp (-b * log m)) atTop (𝓝 0) := by
  simpa using logpow_decay 1 0 hb

private theorem oneModDensity_le_one (m : ℕ) (α : ℝ) : oneModDensity m α ≤ 1 := by
  let L := (⌊exp ((m : ℝ) ^ α)⌋₊).factorial
  rw [oneModDensity_eq_period (Nat.factorial_pos _) (fun d _ hd hx ↦
    Nat.dvd_factorial (by omega) (Nat.le_floor hx.le))]
  apply (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
  have h := Set.ncard_le_ncard (Set.inter_subset_right : oneModDivisible m α ∩ Set.Iio L ⊆ Set.Iio
    L) (Set.finite_Iio _)
  have hL : (Set.Iio L).ncard = L := by rw [← Finset.coe_range, Set.ncard_coe_finset, card_range]
  rw [hL] at h
  exact_mod_cast h

/-- **Density one above Hall's exponent.** For each real $\alpha>1/\log 2$, the natural density
of integers having a divisor $d\equiv1\pmod m$ with $1<d<\exp(m^\alpha)$ tends to one as
$m\to\infty$. -/
public theorem tendsto_oneModDensity_one {α : ℝ} (hα : 1 / log 2 < α) :
    Tendsto (fun m : ℕ ↦ oneModDensity m α) atTop (𝓝 1) := by
  obtain ⟨a, ha, haα⟩ := exists_between hα
  obtain ⟨g, hag, hgα⟩ := exists_between haα
  obtain ⟨γ, hgγ, hγα⟩ := exists_between hgα
  obtain ⟨β, hγβ, hβα⟩ := exists_between hγα
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have ha0 := (one_div_pos.mpr h2).trans ha
  have hg := ha0.trans hag
  have hγ := hg.trans hgγ
  let t := log (a / g)
  have ht : t < 0 := log_neg (div_pos ha0 hg) ((div_lt_one hg).mpr hag)
  have het : exp t = a / g := exp_log (div_pos ha0 hg)
  let d := t * a - (exp t - 1) * g
  have hd : 0 < d := by
    have h := log_lt_sub_one_of_pos (div_pos hg ha0) (ne_of_gt ((one_lt_div ha0).mpr hag))
    have hlog : log (g / a) = -t := by rw [show g / a = (a / g)⁻¹ by simp, log_inv]
    rw [hlog] at h
    dsimp only [d]
    rw [het, sub_mul, div_mul_cancel₀ _ hg.ne']
    nlinarith [(lt_div_iff₀ ha0).mp (show -t + 1 < g / a by linarith)]
  let e := (1 - exp (-1)) * ((β - γ) / 2)
  have hne : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have he : 0 < e := mul_pos (sub_pos.mpr hne) (by linarith)
  have hθ : 0 < a * log 2 - 1 := sub_pos.mpr ((div_lt_iff₀ h2).mp ha)
  have hlim := (((decay hd).add (decay hγ)).add (decay he)).add
    (logpow_decay (12 * exp 10 * (1 + (β - γ))) 2 hθ)
  have hfailure : Tendsto (fun m : ℕ ↦ 1 - oneModDensity m α) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_add] using hlim) (Eventually.of_forall (fun n ↦
        sub_nonneg.mpr (oneModDensity_le_one n α))) ?_
    filter_upwards [scales_fit hγ hγβ hβα, eventually_prime_masses hg hgγ hγβ,
      eventually_ge_atTop (2 : ℕ), log_growth.eventually_ge_atTop 1] with m hfit hmass hm hl
    let l := log (m : ℝ)
    let Y := exp ((m : ℝ) ^ γ)
    let Z := exp ((m : ℝ) ^ β)
    let μ := ∑ p ∈ reducedPrimes m Y, (p : ℝ)⁻¹
    let ν := ∑ p ∈ intervalPrimes Y Z, (p : ℝ)⁻¹
    have hmasses : g * l ≤ μ ∧ μ ≤ 2 * γ * l ∧ (β - γ) / 2 * l ≤ ν := hmass
    apply (supercritical_finite_bound (u := a * l) (v :=
      5 * γ * l) hm ht hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2).trans
    apply add_le_add _ (spectral_decay_bound hm hl hγβ)
    apply add_le_add (add_le_add (exp_le_exp.mpr ?_) (exp_le_exp.mpr ?_)) (exp_le_exp.mpr ?_)
    · have hcoef : exp t - 1 ≤ 0 := sub_nonpos.mpr (exp_le_one_iff.mpr ht.le)
      have h := mul_le_mul_of_nonpos_left hmasses.1 hcoef
      change (exp t - 1) * μ - t * (a * l) ≤ -d * l
      dsimp only [d]
      linarith
    · have hcoef := sub_nonneg.mpr (one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
      have h := mul_le_mul_of_nonneg_left hmasses.2.1 hcoef
      have hl0 : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 1).trans hl
      have hb := mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
        (mul_nonneg hγ.le hl0)
      change (exp 1 - 1) * μ - 5 * γ * l ≤ -γ * l
      linarith
    · have h := mul_le_mul_of_nonpos_left hmasses.2.2 (sub_nonpos.mpr hne.le)
      change (exp (-1) - 1) * ν ≤ -e * l
      dsimp only [e]
      linarith
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hfailure

end MathlibExt.NumberTheory.OneModDivisorDensity
