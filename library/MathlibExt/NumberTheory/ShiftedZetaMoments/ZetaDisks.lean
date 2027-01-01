/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# Zeta bounds on disks at large height

Absolute convergence gives uniform bounds for the reciprocal of the zeta function and the
logarithmic derivative on closed half-planes strictly to the right of one. On a disk of radius
`39 / 20` about `2 + i v`, with `T / 4 ≤ v ≤ 3 * T` and `128 ≤ T`, the zeta function is analytic
and bounded by `T ^ 2`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Metric Complex ArithmeticFunction

/-- Absolute convergence of an L-series at `s` bounds its norm anywhere in the closed half-plane
`re z ≥ re s` by the sum of term norms at `s`. This sums `LSeries.norm_term_le_of_re_le_re`. -/
theorem norm_LSeries_le_of_re_le {a : ℕ → ℂ} {s z : ℂ}
    (ha : LSeriesSummable a s) (hz : s.re ≤ z.re) :
    ‖LSeries a z‖ ≤ ∑' n, ‖LSeries.term a s n‖ := by
  have h := LSeries.norm_term_le_of_re_le_re a hz
  have hsum := (summable_norm_iff.mpr ha).of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum h (summable_norm_iff.mpr ha))

/-- For any `b > 1`, a positive constant `C` bounds the norm of the logarithmic derivative
of zeta and satisfies `1 ≤ C * ‖ζ(s)‖` throughout `re s ≥ b`. -/
theorem exists_zeta_bounds {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, b ≤ s.re →
      1 ≤ C * ‖riemannZeta s‖ ∧ ‖logDeriv riemannZeta s‖ ≤ C := by
  let a : ℕ → ℂ := fun n => moebius n
  let v : ℕ → ℂ := fun n => vonMangoldt n
  let B := fun f => ∑' n, ‖LSeries.term f b n‖
  have ha : LSeriesSummable a b := LSeriesSummable_moebius_iff.mpr (by simpa using hb)
  have hv : LSeriesSummable v b := LSeriesSummable_vonMangoldt (by simpa using hb)
  refine ⟨max 1 (max (B a) (B v)), lt_max_of_lt_left zero_lt_one, fun s hs => ?_⟩
  have hs' := hb.trans_le hs
  constructor
  · have he : riemannZeta s * LSeries a s = 1 := by
      rw [← LSeries_zeta_eq_riemannZeta hs']
      exact LSeries_zeta_mul_Lseries_moebius hs'
    calc
      1 = ‖LSeries a s‖ * ‖riemannZeta s‖ := by rw [mul_comm, ← norm_mul, he, norm_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((norm_LSeries_le_of_re_le ha hs).trans
        (le_max_of_le_right (le_max_left _ _))) (norm_nonneg _)
  · have he : LSeries v s = -logDeriv riemannZeta s := by
      rw [logDeriv_apply, ← neg_div]
      exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'
    rw [← norm_neg, ← he]
    exact (norm_LSeries_le_of_re_le hv hs).trans (le_max_of_le_right (le_max_right _ _))

/-- For `T ≥ 128` and `T / 4 ≤ v ≤ 3 * T`, each point in the closed disk of radius `39 / 20`
about `2 + i v` has positive real part and is distinct from `1`. Zeta is analytic there and its
norm is at most `T ^ 2`, by `MetaMathlibExt.norm_riemannZeta_le_of_re_pos`. -/
theorem zeta_disk_bounds {T v : ℝ} (hT : 128 ≤ T) (hv : T / 4 ≤ v) (hv' : v ≤ 3 * T)
    {s : ℂ} (hs : s ∈ closedBall (2 + v * I : ℂ) (39 / 20)) :
    0 < s.re ∧ s ≠ 1 ∧ AnalyticAt ℂ riemannZeta s ∧ ‖riemannZeta s‖ ≤ T ^ 2 := by
  have hd : ‖s - (2 + v * I)‖ ≤ 39 / 20 := by rwa [mem_closedBall, dist_eq_norm] at hs
  have hr := (abs_le.mp ((abs_re_le_norm _).trans hd)).1
  have hi := (abs_le.mp ((abs_im_le_norm _).trans hd)).1
  norm_num at hr hi
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hi; linarith
  have hre : 0 < s.re := by linarith
  refine ⟨hre, hs1, analyticOn_riemannZeta s hs1, ?_⟩
  have him : 1 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (im_le_norm _)
    simp only [sub_im, one_im]
    linarith
  have hn : ‖s‖ ≤ 4 * T := by
    have h := norm_add_le (2 : ℂ) (v * I)
    norm_num [norm_mul, abs_of_nonneg (show 0 ≤ v by linarith)] at h
    linarith [norm_le_norm_sub_add s (2 + v * I)]
  refine (MetaMathlibExt.norm_riemannZeta_le_of_re_pos hre hs1).trans ?_
  have hdiv : ‖s‖ / s.re ≤ 80 * T := by
    rw [div_le_iff₀ hre]
    nlinarith [show 0 ≤ T by linarith, show 1 / 20 ≤ s.re by linarith]
  nlinarith [one_div_le_one_div_of_le zero_lt_one him]

end MathlibExt.NumberTheory.ShiftedZetaMoments
