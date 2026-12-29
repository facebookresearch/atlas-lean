/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Residues
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Jensen

/-!
# Growth on circles for the completed beta function

For every sufficiently large natural `n`, the modulus of the centered completed beta function on
the circle of radius `4n` is at most `n^(10n)` times its central modulus. The functional
equation reduces the estimate to the right half-plane.
-/

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex DirichletCharacter Filter Set

private lemma gamma_bound {n : ℕ} (hn : 5 ≤ (n : ℝ)) (hg : Real.Gamma (3 / 4) ≤ n)
    {s : ℂ} (hs : 3 / 4 ≤ s.re) (hs' : s.re ≤ 2 * n + 1) :
    ‖Gamma s‖ ≤ (n : ℝ) ^ (4 * n) := by
  have hn' : 5 ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by linarith
  refine (MetaMathlibExt.norm_Gamma_le_Gamma_re (by linarith : 0 < s.re)).trans ?_
  have hm : s.re ∈ Icc (3 / 4 : ℝ) (↑(2 * n : ℕ) + 1) := ⟨hs, by push_cast; exact hs'⟩
  refine (Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num) (by
    rw [Set.mem_Ioi]; positivity) hm).trans ?_
  rw [Real.Gamma_nat_eq_factorial]
  refine max_le (hg.trans (le_self_pow₀ h1 (by omega))) ?_
  have hp : (2 * n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by exact_mod_cast Nat.factorial_le_pow (2 * n)
    _ ≤ ((n : ℝ) ^ 2) ^ (2 * n) := pow_le_pow_left₀ (by positivity) (by push_cast; exact hp) _
    _ = _ := by rw [← pow_mul]; congr 1; omega

private lemma right_bound {n : ℕ} (hn : 5 ≤ (n : ℝ)) (hg : Real.Gamma (3 / 4) ≤ n)
    (hb : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖chi.LFunction s‖ ≤ ‖s‖ * n)
    {z : ℂ} (hz : ‖z‖ = 4 * n) (hr : 0 ≤ z.re) :
    ‖completed z‖ ≤ (n : ℝ) ^ 3 * n ^ (4 * n) := by
  let s := z + 1 / 2
  have hs : 1 / 2 ≤ s.re := by simp [s, hr]
  have hnorm : ‖s‖ ≤ 5 * n := by
    refine (norm_add_le z (1 / 2)).trans ?_
    rw [hz, norm_div, norm_one, norm_ofNat]; linarith
  have hB : ‖chi.LFunction s‖ ≤ (n : ℝ) ^ 3 := by
    refine (hb _ hs).trans ?_
    calc
      _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  have hG : ‖Gammaℝ (s + 1)‖ ≤ (n : ℝ) ^ (4 * n) := by
    have hu : s.re ≤ 4 * n + 1 / 2 := by
      simp only [s, add_re, div_ofNat_re, one_re]
      linarith [re_le_norm z]
    have he : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
    rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Real.two_le_pi]) ?_)).trans (gamma_bound hn hg (by linarith) (by linarith))
    simp only [div_ofNat_re, neg_re, add_re, one_re]; linarith
  have he : chi.LFunction s = completed z / Gammaℝ (s + 1) := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)), chi_odd.gammaFactor_def]
    rfl
  rw [(eq_div_iff (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))).mp he |>.symm, norm_mul]
  exact mul_le_mul hB hG (norm_nonneg _) (by positivity)

private lemma circle_bound {n : ℕ} (hn : 5 ≤ (n : ℝ)) (hg : Real.Gamma (3 / 4) ≤ n)
    (hb : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖chi.LFunction s‖ ≤ ‖s‖ * n)
    {z : ℂ} (hz : ‖z‖ = 4 * n) :
    ‖completed z‖ ≤ (n : ℝ) ^ (4 * n) * (n ^ 3 * n ^ (4 * n)) := by
  rcases le_total 0 z.re with hr | hr
  · exact (right_bound hn hg hb hz hr).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
  have he : completed z = (↑(4 : ℕ) : ℂ) ^ (-z) * chi.rootNumber * completed (-z) := by
    unfold completed
    rw [show z + 1 / 2 = 1 - (-z + 1 / 2) by ring, chi_primitive.completedLFunction_one_sub,
      chi_quadratic.inv, add_sub_cancel_right]
  rw [he, norm_mul, norm_mul, norm_rootNumber chi_primitive, mul_one,
    norm_natCast_cpow_of_pos (by decide : 0 < 4), neg_re]
  refine mul_le_mul ?_ (right_bound hn hg hb (by rwa [norm_neg]) (by simpa))
    (norm_nonneg _) (by positivity)
  have hu : -z.re ≤ ((4 * n : ℕ) : ℝ) := by
    push_cast; linarith [neg_le_abs z.re, abs_re_le_norm z]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _

/-- On circles of radius $4n$ around the central point, the completed beta function is
bounded by its central modulus times $n^{10n}$ for all sufficiently large integers $n$. -/
public theorem completed_growth : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 4 * n →
    ‖completed z‖ ≤ Real.exp (10 * n * Real.log n) * ‖completed 0‖ := by
  obtain ⟨C, hC⟩ := beta_bound
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 5), ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (Real.Gamma (3 / 4))),
    ht.eventually (eventually_ge_atTop ‖completed 0‖⁻¹)] with n hn hc hg hf z hz
  have hb (s : ℂ) (hs : 1 / 2 ≤ s.re) : ‖chi.LFunction s‖ ≤ ‖s‖ * n :=
    (hC s hs).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have h1 : 1 ≤ (n : ℝ) := by linarith
  have hn' : 5 ≤ n := by exact_mod_cast hn
  have he : Real.exp (10 * n * Real.log n) = (n : ℝ) ^ (10 * n) := by
    rw [show (10 : ℝ) * n = ↑(10 * n : ℕ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [he, ← div_le_iff₀ (norm_pos_iff.mpr completed_zero_ne), div_eq_mul_inv]
  refine (mul_le_mul (circle_bound hn hg hb hz) hf (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_succ]
  exact pow_le_pow_right₀ h1 (by omega)

end MathlibExt.NumberTheory.ChebyshevRace
