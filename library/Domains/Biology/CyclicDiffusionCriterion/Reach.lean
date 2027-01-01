/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Balls
public import Domains.Biology.CyclicDiffusionCriterion.Kernel
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Uniform access on one face

Choose a step size valid on a box containing the entire chain. Aim two step lengths toward
the target so that even after a one-step error the distance decreases by a full step.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}

private theorem aim {s A : ℝ} (hs : 0 < s) (ha : s ≤ A) (n : ℕ) (x y : S → ℝ)
    (hx : dist x y ≤ A) (hn : dist x y ≤ (n + 2 : ℝ) * s) :
    ∃ z : S → ℝ, dist x z ≤ 3 * s ∧
      ∀ u ∈ ball z s, dist u y ≤ A ∧ dist u y ≤ (n + 1 : ℝ) * s := by
  by_cases h : dist x y ≤ 2 * s
  · refine ⟨y, by linarith, ?_⟩
    intro u hu
    rw [mem_ball] at hu
    exact ⟨hu.le.trans ha, by nlinarith [show 0 ≤ (n : ℝ) * s by positivity]⟩
  have hp : 0 < dist x y := by linarith
  let q := 2 * s / dist x y
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one hp).mpr (le_of_not_ge h)
  have eq : q * dist x y = 2 * s := div_mul_cancel₀ _ hp.ne'
  refine ⟨AffineMap.lineMap x y q, ?_, ?_⟩
  · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hq, eq]
    linarith
  intro u hu
  have e := (dist_triangle u (AffineMap.lineMap x y q) y).trans_lt
    (add_lt_add_left (mem_ball.mp hu) _)
  rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq'),
    sub_mul, one_mul, eq] at e
  constructor <;> linarith

private theorem chain (hp : IsKolmogorovDiffusion d P) {s A p : ℝ} (hs : 0 < s) (ha : s ≤ A)
    (hq : 0 < p) {T : ℝ≥0} (y : S → ℝ)
    (h : ∀ x ∈ box S (A + ‖y‖), ∀ z : S → ℝ, dist (chart S x) z ≤ 3 * s →
      p ≤ (P x).real {ω | chart S (ω T) ∈ ball z s})
    (n : ℕ) (x : State) (hx : x ∈ states S) (hd : dist (chart S x) y ≤ A)
    (hn : dist (chart S x) y ≤ (n + 1 : ℝ) * s) :
    p ^ (n + 1) ≤ (transition P ((n + 1) • T) x).real (chart S ⁻¹' ball y s) := by
  have step (x : State) (hx : x ∈ states S) (hd : dist (chart S x) y ≤ A)
      (z : S → ℝ) (hz : dist (chart S x) z ≤ 3 * s) :
      p ≤ (transition P T x).real (chart S ⁻¹' ball z s) := by
    have hx' : x ∈ box S (A + ‖y‖) := by
      refine mem_box.mpr ⟨hx, ?_⟩
      have e := dist_triangle (chart S x) y 0
      rw [dist_zero_right, dist_zero_right] at e
      exact e.trans (add_le_add hd le_rfl)
    rw [measureReal_def, transition, Kernel.map_apply' _ (continuous_eval_const T).measurable _
      (measurable_chart S measurableSet_ball)]
    exact h x hx' z hz
  induction n generalizing x with
  | zero =>
    simp only [zero_add, pow_one, one_smul]
    exact step x hx hd y (by norm_num at hn; linarith)
  | succ n ih =>
    have hn' : dist (chart S x) y ≤ (n + 2 : ℝ) * s := by push_cast at hn; linarith
    obtain ⟨z, hz, he⟩ := aim hs ha n (chart S x) y hd hn'
    rw [succ_nsmul, add_comm _ T, pow_succ, mul_comm]
    refine (mul_le_mul_of_nonneg_right (step x hx hd z hz) (by positivity : 0 ≤ p ^ (n + 1))).trans
      (transition_lower hp T ((n + 1) • T) x (measurable_chart S measurableSet_ball)
        (measurable_chart S measurableSet_ball) ?_)
    filter_upwards [transition_face hp T hx] with u hu
    intro hmem
    exact ih u hu (he _ hmem).1 (he _ hmem).2

/-- On a nonempty face of a Kolmogorov diffusion satisfying the standing assumptions,
from all starts in a given closed log box of nonnegative radius, there is a common positive
time and a common positive probability lower bound for the active log coordinates to belong
to any prescribed ball of positive radius. -/
public theorem reach [Nonempty S] (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {R : ℝ} (hr : 0 ≤ R) (y : S → ℝ) {r : ℝ} (hr' : 0 < r) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ p : ℝ, 0 < p ∧
      ∀ x ∈ box S R, p ≤ (transition P T x).real (chart S ⁻¹' ball y r) := by
  have := hp.probability
  let A := R + ‖y‖ + 1
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨p, hq, h⟩ := small_move (S := S) hd hp (R := A + ‖y‖) (by positivity)
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < min A r ∧
      ∀ x ∈ box S (A + ‖y‖), ∀ z : S → ℝ, dist (chart S x) z ≤ 3 * s →
        p ≤ (P x).real {ω | chart S (ω (s ^ 2).toNNReal) ∈ ball z s} := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min ha hr')), h] with s hs h' e
    exact ⟨hs, h', e⟩
  obtain ⟨s, hs, hsmall, e⟩ := hm.exists
  obtain ⟨ha', hr''⟩ := lt_min_iff.mp hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (A / s)
  have hn' := (div_lt_iff₀ hs).mp hn
  have ht : 0 < (s ^ 2).toNNReal := Real.toNNReal_pos.mpr (sq_pos_of_pos hs)
  refine ⟨(n + 1) • (s ^ 2).toNNReal, by positivity, p ^ (n + 1), by positivity, ?_⟩
  intro x hx
  obtain ⟨hmem, hv⟩ := mem_box.mp hx
  have hdist : dist (chart S x) y ≤ A := by
    have e' := dist_triangle (chart S x) 0 y
    rw [dist_zero_right, dist_zero_left] at e'
    unfold A
    linarith
  have hchain := chain hp hs ha'.le hq y e n x hmem hdist (by linarith)
  exact hchain.trans (measureReal_mono (preimage_mono (ball_subset_ball hr''.le)))

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face
