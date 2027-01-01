/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Moving arguments and marked first moments of Laplace transforms

For nonnegative, a.e. measurable random variables on a probability space, pointwise convergence
of their Laplace transforms to a continuous function on `(0, ∞)` also gives convergence along
arguments tending to a positive limit. If the limiting transform is differentiable there, the
tilted first moments along the same arguments converge to minus its derivative.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory Filter Topology Real Set

private noncomputable abbrev step (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
private theorem step_pos (j : ℕ) : 0 < step j := by dsimp [step]; positivity
private theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem between_limits {v : ℝ} {f : ℕ → ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 v))
    (h : ∀ᶠ j in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a j - ε < f n ∧ f n < b j + ε) :
    Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j, hl, hu, hj⟩ := ((ha.eventually_const_lt (show v - ε / 2 < v by linarith)).and
    ((hb.eventually_lt_const (show v < v + ε / 2 by linarith)).and h)).exists
  filter_upwards [hj (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hn.1, hn.2]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Ω → ℝ) (hm : ∀ n, AEMeasurable (S n) P) (hs : ∀ n x, 0 ≤ S n x)

private noncomputable abbrev lap (n : ℕ) (t : ℝ) := ∫ x, exp (-(t * S n x)) ∂P

include hm hs in
private theorem kernel_int {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : Integrable (fun x =>
    exp (-(t * S n x))) P :=
  Integrable.of_bound ((hm n).const_mul t).neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ht (hs n x)))))

include hs hm in
private theorem kernel_anti (n : ℕ) {s t : ℝ} (hs' : 0 ≤ s) (hst : s ≤ t) : lap P S n t ≤
    lap P S n s :=
  integral_mono (kernel_int P S hm hs (hs'.trans hst) n) (kernel_int P S hm hs hs' n)
    (fun x => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (hs n x))))

variable {L : ℝ → ℝ} (hL : ∀ t, 0 < t → Tendsto (fun n => ∫ x,
    exp (-(t * S n x)) ∂P) atTop (𝓝 (L t)))
    (hC : ∀ t, 0 < t → ContinuousAt L t)

include hm hs hL hC in
/-- Pointwise convergence of Laplace transforms extends to moving positive arguments at
which the limiting transform is continuous. -/
public theorem laplace_moving {q : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hq : Tendsto q atTop (𝓝 a)) :
    Tendsto (fun n => (∫ x, exp (-(q n * S n x)) ∂P)) atTop (𝓝 (L a)) := by
  have hplus := step_lim.const_add a
  have hminus := step_lim.const_sub a
  rw [add_zero] at hplus
  rw [sub_zero] at hminus
  apply between_limits ((hC a ha).tendsto.comp hplus) ((hC a ha).tendsto.comp hminus)
  filter_upwards [hminus.eventually_const_lt ha] with j hj
  intro ε hε
  have h1 := hL (a + step j) (add_pos ha (step_pos _))
  have h2 := hL (a - step j) hj
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ hε),
    h2.eventually_lt_const (lt_add_of_pos_right _ hε),
    hq.eventually_const_lt (sub_lt_self _ (step_pos j)),
      hq.eventually_lt_const (lt_add_of_pos_right _ (step_pos j))]
    with n hl hu hlq huq
  exact ⟨hl.trans_le (kernel_anti P S hm hs n (hj.trans hlq).le huq.le),
    (kernel_anti P S hm hs n hj.le hlq.le).trans_lt hu⟩

private theorem divided_bounds (x t h : ℝ) (hh : 0 < h) :
    (exp (-(t * x)) - exp (-((t + h) * x))) / h ≤ x * exp (-(t * x)) ∧
      x * exp (-(t * x)) ≤ (exp (-((t - h) * x)) - exp (-(t * x))) / h := by
  rw [div_le_iff₀ hh, le_div_iff₀ hh, add_mul, sub_mul, neg_add, neg_sub,
    sub_eq_add_neg (h * x), exp_add, exp_add]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(h * x))) (exp_pos (-(t * x))).le]
  · nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (h * x)) (exp_pos (-(t * x))).le]

/-- Continuity of Laplace limits at moving positive arguments, together with convergence
of the tilted first moments when the limiting transform is differentiable there. -/
public theorem laplace_moving_and_first {q : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hq : Tendsto q atTop (𝓝 a))
    (hd : HasDerivAt L b a) (hm : ∀ n, AEMeasurable (S n) P) (hs : ∀ n x, 0 ≤ S n x)
    (hL : ∀ t, 0 < t → Tendsto (fun n => ∫ x, exp (-(t * S n x)) ∂P) atTop (𝓝 (L t)))
    (hC : ∀ t, 0 < t → ContinuousAt L t) :
    Tendsto (fun n => ∫ x, exp (-(q n * S n x)) ∂P) atTop (𝓝 (L a)) ∧
    Tendsto (fun n => ∫ x, S n x * exp (-(q n * S n x)) ∂P) atTop (𝓝 (-b)) := by
  have hmov := laplace_moving P S hm hs hL hC ha hq
  refine ⟨hmov, ?_⟩
  have hne : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨step_lim, .of_forall fun j => (step_pos j).ne'⟩
  have hne' : Tendsto (fun j => -step j) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using step_lim.neg, .of_forall fun j => neg_ne_zero.mpr (step_pos j).ne'⟩
  have hp : Tendsto (fun j => (L a - L (a + step j)) / step j) atTop (𝓝 (-b)) := by
    apply ((hd.tendsto_slope_zero.comp hne).neg).congr; intro j
    simp only [Function.comp_apply, smul_eq_mul]; ring
  have hn : Tendsto (fun j => (L (a - step j) - L a) / step j) atTop (𝓝 (-b)) := by
    apply ((hd.tendsto_slope_zero.comp hne').neg).congr; intro j
    simp only [Function.comp_apply, smul_eq_mul, inv_neg, sub_eq_add_neg]; ring
  apply between_limits hp hn
  filter_upwards [step_lim.eventually_lt_const ha] with j hj
  let s := step j
  have hsp : 0 < s := step_pos _
  intro ε hε
  have hp' := laplace_moving P S hm hs hL hC (add_pos ha hsp) (hq.add_const s)
  have hn' := laplace_moving P S hm hs hL hC (sub_pos.mpr hj) (hq.sub_const s)
  have hlow := ((hmov.sub hp').div_const s).eventually_const_lt (sub_lt_self _ hε)
  have hupp := ((hn'.sub hmov).div_const s).eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [hlow, hupp, hq.eventually_const_lt hj] with n hlow' hupp' hqn
  have hbd (x : Ω) := divided_bounds (S n x) (q n) s hsp
  have hqpos : 0 < q n := hsp.trans hqn
  have hI : Integrable (fun x => S n x * exp (-(q n * S n x))) P := by
    refine Integrable.of_bound ((hm n).mul (((hm n).const_mul _).neg.exp)).aestronglyMeasurable
      (1 / q n) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hs ..) (exp_pos _).le), exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (exp_pos _) hqpos]
    linarith [add_one_le_exp (q n * S n x), mul_comm (q n) (S n x)]
  have hI0 := kernel_int P S hm hs hqpos.le n
  have hI1 := kernel_int P S hm hs (add_pos hqpos hsp).le n
  have hI2 := kernel_int P S hm hs (sub_pos.mpr hqn).le n
  have h1 := integral_mono ((hI0.sub hI1).div_const s) hI (fun x => (hbd x).1)
  have h2 := integral_mono hI ((hI2.sub hI0).div_const s) (fun x => (hbd x).2)
  change (∫ x, (exp (-(q n * S n x)) - exp (-((q n + s) * S n x))) / s ∂P) ≤ _ at h1
  change _ ≤ (∫ x, (exp (-((q n - s) * S n x)) - exp (-(q n * S n x))) / s ∂P) at h2
  rw [integral_div, integral_sub hI0 hI1] at h1
  rw [integral_div, integral_sub hI2 hI0] at h2
  exact ⟨hlow'.trans_le h1, h2.trans_lt hupp'⟩

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
