/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An obstruction to polynomial approximation in area norm

Stop a Poisson average on successive circles where `f` is large. One fixed exit suffices:
its negative contribution can outweigh a common summable upper bound for all the others.
The surviving mass is sent to zero with the polynomial fixed, before using approximation.
Only the error at zero and the mean squared error on circles are needed.
-/

open MeasureTheory Filter Topology Metric Finset Real
open scoped ENNReal

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

/-- Area norm of the error in approximating one by `p` times `f` on the open unit disc. -/
@[expose] public def error (f : ℂ → ℂ) (p : Polynomial ℂ) : ℝ≥0∞ :=
  eLpNorm (fun z => p.eval z * f z - 1) 2 (volume.restrict (ball 0 1))

/-- The angular mean squared error at radius `r` for the same approximation. -/
@[expose] public def moment (f : ℂ → ℂ) (p : Polynomial ℂ) (r : ℝ) : ℝ :=
  circleAverage (fun z => ‖p.eval z * f z - 1‖ ^ 2) 0 r

/-- The logarithm of the modulus of `p` with the modulus cut off below at `δ`. -/
@[expose] public def capped (p : Polynomial ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  log (max δ ‖p.eval z‖)

/-- For each polynomial and positive cut-off, finite exit sums dominate the capped log at
zero up to a remainder tending to zero. An affine upper bound in the squared error on the
part of circle `n` where `‖f‖ ≥ exp (L n)` contributes its constant times `m n` plus its
nonnegative slope times the full angular mean squared error. -/
@[expose] public def ExitEstimate (f : ℂ → ℂ) (r L m : ℕ → ℝ) : Prop :=
  ∀ (p : Polynomial ℂ) (δ : ℝ), 0 < δ → ∃ u v : ℕ → ℝ,
    Tendsto v atTop (𝓝 0) ∧ (∀ N, capped p δ 0 ≤ ∑ n ∈ range N, u n + v N) ∧
    ∀ (n : ℕ) (a d : ℝ), 0 ≤ d →
      (∀ z ∈ sphere (0 : ℂ) (r n), exp (L n) ≤ ‖f z‖ →
        capped p δ z ≤ a + d * ‖p.eval z * f z - 1‖ ^ 2) →
      u n ≤ a * m n + d * moment f p (r n)

private theorem log_bound {x a : ℝ} (hx : 0 < x) :
    log x ≤ a + exp (-2 * a) * x ^ 2 / 2 := by
  have h := log_le_sub_one_of_pos (show 0 < exp (-2 * a) * x ^ 2 by positivity)
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow] at h
  push_cast at h
  linarith

private theorem on_exit {w y : ℂ} {a L δ : ℝ} (hδ : 0 < δ) (hc : δ ≤ exp a)
    (ha : 0 ≤ a + L) (hy : exp L ≤ ‖y‖) :
    log (max δ ‖w‖) ≤ a + 1 + exp (-2 * (a + L)) * ‖w * y - 1‖ ^ 2 := by
  rcases le_total ‖w‖ δ with h | h
  · rw [max_eq_left h]
    exact (log_le_iff_le_exp hδ).mpr (hc.trans (exp_le_exp.mpr
      (by linarith [show 0 ≤ exp (-2 * (a + L)) * ‖w * y - 1‖ ^ 2 by positivity])))
  rw [max_eq_right h]
  have ht := norm_le_norm_sub_add (w * y) 1
  rw [norm_mul, norm_one] at ht
  have hprod := (mul_le_mul_of_nonneg_left hy (norm_nonneg w)).trans ht
  have hs : (‖w‖ * exp L) ^ 2 ≤ 2 * (1 + ‖w * y - 1‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (by positivity) hprod 2, sq_nonneg (‖w * y - 1‖ - 1)]
  have hd : exp (-2 * (a + L)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he : exp (-2 * a) * ‖w‖ ^ 2 = exp (-2 * (a + L)) * (‖w‖ * exp L) ^ 2 := by
    rw [mul_pow, sq (exp L), ← exp_add, mul_left_comm, ← exp_add,
      show -2 * (a + L) + (L + L) = -2 * a by ring, mul_comm]
  refine (log_bound (a := a) (hδ.trans_le h)).trans ?_
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hs (exp_pos (-2 * (a + L))).le]

private def budget (q : ℝ) (n : ℕ) : ℝ :=
  (100 * (n + 1 : ℝ) ^ 2 + 1) * q ^ n + (1 / 2 : ℝ) ^ n

private theorem budget_summable {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) :
    Summable (budget q) := by
  have h : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 h).mul_left 100
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 200
  have h₀ := (summable_geometric_of_lt_one hq hql).mul_left 101
  refine (((h₂.add h₁).add h₀).add summable_geometric_two).congr fun n => ?_
  simp only [budget]
  ring

private theorem large_exit {c : ℝ} {m L : ℕ → ℝ} (hc : 0 < c)
    (hm : ∀ n, c * (1 / 2 : ℝ) ^ n ≤ m n) (hl : ∀ n, (16 : ℝ) ^ n + 1 ≤ L n)
    (B : ℝ) : ∃ k, B < (L k - 1) * m k := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)
  obtain ⟨k, hk⟩ := (hpow.eventually (eventually_gt_atTop (B / c))).exists
  refine ⟨k, ((div_lt_iff₀ hc).mp hk).trans_le ?_⟩
  calc
    (8 : ℝ) ^ k * c = 16 ^ k * (c * (1 / 2 : ℝ) ^ k) := by
      rw [mul_left_comm, ← mul_pow]
      ring_nf
    _ ≤ _ := mul_le_mul (by linarith [hl k]) (hm k) (by positivity) (by
      linarith [hl k, show 0 ≤ (16 : ℝ) ^ k by positivity])

private theorem bound_at_zero {u v b : ℕ → ℝ} {x : ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hx : ∀ N, x ≤ ∑ n ∈ range N, u n + v N) (hb : Summable b) (hb₀ : ∀ n, 0 ≤ b n)
    (hu : ∀ n, u n ≤ b n) (k : ℕ) : x ≤ u k + ∑' n, b n := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun N => u k + (∑' n, b n) + v N) atTop (𝓝 (u k + ∑' n, b n)) by
      simpa using hv.const_add (u k + ∑' n, b n))
  filter_upwards [eventually_gt_atTop k] with N hN
  refine (hx N).trans (add_le_add_left ?_ _)
  rw [← sum_erase_add _ u (mem_range.mpr hN), add_comm]
  exact add_le_add_right ((sum_le_sum (fun n _ => hu n)).trans
    (hb.sum_le_tsum _ fun n _ => hb₀ n)) _

private theorem uniform_bound {q : ℝ} {r L m u : ℕ → ℝ} {f : ℂ → ℂ} {p : Polynomial ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hr : ∀ n, r n < 1)
    (hl : ∀ n, (16 : ℝ) ^ n + 1 ≤ L n) (hm : ∀ n, m n ≤ q ^ n)
    (hs : ∀ n : ℕ, exp (-2 * (100 * (n + 1 : ℝ) ^ 2 + L n)) ≤ (1 / 2 : ℝ) ^ n * (1 - r n))
    (he : ∀ n, moment f p (r n) ≤ 1 / (1 - r n))
    (hu : ∀ (n : ℕ) (a d : ℝ), 0 ≤ d →
      (∀ z ∈ sphere (0 : ℂ) (r n), exp (L n) ≤ ‖f z‖ →
        capped p δ z ≤ a + d * ‖p.eval z * f z - 1‖ ^ 2) →
      u n ≤ a * m n + d * moment f p (r n)) : ∀ n, u n ≤ budget q n := by
  intro n
  let a := 100 * (n + 1 : ℝ) ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hL : 0 ≤ L n := le_trans (by positivity) (hl n)
  have hgap := sub_pos.mpr (hr n)
  refine (hu n (a + 1) (exp (-2 * (a + L n))) (exp_pos _).le
    (fun _ _ hy => on_exit hδ (hd.trans (one_le_exp_iff.mpr ha)) (add_nonneg ha hL) hy)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (hm n) (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_left (he n) (exp_pos _).le).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact (div_le_iff₀ hgap).mpr (hs n)

private theorem separation {q : ℝ} {r L m : ℕ → ℝ} {f : ℂ → ℂ} {p : Polynomial ℂ}
    (hq : 0 ≤ q) (hql : q < 1) (hr : ∀ n, r n < 1) (hl : ∀ n, (16 : ℝ) ^ n + 1 ≤ L n)
    (hm : ∀ n, m n ≤ q ^ n)
    (hs : ∀ n : ℕ, exp (-2 * (100 * (n + 1 : ℝ) ^ 2 + L n)) ≤ (1 / 2 : ℝ) ^ n * (1 - r n))
    (hw : ExitEstimate f r L m) (k : ℕ) (hk : (∑' n, budget q n) + 2 < (L k - 1) * m k)
    (he : ∀ n, moment f p (r n) ≤ 1 / (1 - r n)) (he' : moment f p (r k) ≤ 1) :
    ‖p.eval 0‖ < 1 / 2 := by
  let δ := exp (-L k)
  have hδ : 0 < δ := exp_pos _
  have hd : δ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_trans (by positivity) (hl k)))
  obtain ⟨u, v, hv, hx, hu⟩ := hw p δ hδ
  have hbound := bound_at_zero hv hx (budget_summable hq hql)
    (fun n => by unfold budget; positivity) (uniform_bound hδ hd hr hl hm hs he hu) k
  have hexit := hu k (-L k + 1) (exp (-2 * (-L k + L k))) (exp_pos _).le
    (fun _ _ hy => on_exit hδ le_rfl (by linarith) hy)
  rw [neg_add_cancel, mul_zero, exp_zero, one_mul] at hexit
  by_contra! hzero
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
    (hzero.trans (le_max_right δ ‖p.eval 0‖))
  rw [one_div, log_inv] at hlog
  unfold capped at hbound
  linarith [log_two_lt_d9]

/-- Suppose the exit estimate holds at radii below one with log thresholds at least
`16^n + 1`, and the reciprocal radial gaps are bounded as in `hs`. Suppose the masses lie
between `c / 2^n` and `q^n` with `c > 0` and `0 ≤ q < 1`. If errors of area norm below one
control the error at zero and angular second moments as in `he`, no polynomial multiples
of `f` approximate one arbitrarily closely in the area norm. -/
public theorem exit_obstruction {c q : ℝ} {r L m : ℕ → ℝ} {f : ℂ → ℂ}
    (hc : 0 < c) (hq : 0 ≤ q) (hql : q < 1) (hr : ∀ n, r n < 1)
    (hl : ∀ n, (16 : ℝ) ^ n + 1 ≤ L n) (hm : ∀ n, c * (1 / 2 : ℝ) ^ n ≤ m n)
    (hm' : ∀ n, m n ≤ q ^ n)
    (hs : ∀ n : ℕ, exp (-2 * (100 * (n + 1 : ℝ) ^ 2 + L n)) ≤ (1 / 2 : ℝ) ^ n * (1 - r n))
    (hw : ExitEstimate f r L m)
    (he : ∀ p, error f p < 1 → ‖p.eval 0 - 1‖ ^ 2 ≤ (error f p).toReal ^ 2 ∧
      ∀ n, moment f p (r n) ≤ (error f p).toReal ^ 2 / (1 - r n)) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ p, ε ≤ error f p := by
  obtain ⟨k, hk⟩ := large_exit hc hm hl ((∑' n, budget q n) + 2)
  refine ⟨ENNReal.ofReal (min (1 / 2) (1 - r k)), ENNReal.ofReal_pos.mpr
    (lt_min (by norm_num) (sub_pos.mpr (hr k))), fun p => ?_⟩
  by_contra! hp
  have hp' := ENNReal.toReal_lt_of_lt_ofReal hp
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hp'
  have h1 : error f p < 1 := hp.trans_le (ENNReal.ofReal_le_one.mpr
    ((min_le_left _ _).trans (by norm_num)))
  obtain ⟨h0, hn⟩ := he p h1
  have hn0 := ENNReal.toReal_nonneg (a := error f p)
  have hsq : (error f p).toReal ^ 2 ≤ (error f p).toReal := by nlinarith
  have hsmall := separation hq hql hr hl hm' hs hw k hk
    (fun n => (hn n).trans (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (hr n).le)))
    ((hn k).trans ((div_le_one (sub_pos.mpr (hr k))).mpr (hsq.trans hb.le)))
  have ht := norm_sub_norm_le (1 : ℂ) (p.eval 0)
  rw [norm_one, norm_sub_rev] at ht
  nlinarith

end MathlibExt.Analysis.BergmanPlateaux
