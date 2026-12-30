/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.Box
public import Domains.Biology.CancerGenomics.DetectionDelay.DelayLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform error on a finite cylinder

At a maximum of the absolute value the stopped expectation bounds the maximum by
`n + M/n³`. The resulting bound controls the difference between the stopped payoff
and the accumulated cutoff path by path. Only the payoff needs to be measurable.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

/-- A reflected approximation with potential error at most `1/n⁴`, its backward
field, and the three derivative fields on `[0,n] × [-n,0]`. -/
structure Cylinder (f : ℝ → ℝ) (η σ n : ℝ) where
  χ : ℝ → ℝ
  V : ℝ → ℝ → ℝ
  H : ℝ → ℝ → ℝ
  w : ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ
  wx : ℝ → ℝ → ℝ
  wxx : ℝ → ℝ → ℝ
  data : BoxData f η σ n (1 / n ^ 4) χ V H
  field : BackwardBox σ n V H w wt wx wxx

variable {f : ℝ → ℝ} {η σ n a x : ℝ} {Y : ℝ → ℝ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ}

/-- A continuously differentiable input and positive noise and horizon give a
reflected approximation. -/
theorem cylinder_nonempty (hf : ContDiff ℝ 1 f) (η : ℝ) (hσ : 0 < σ) (hn : 0 < n) :
    Nonempty (Cylinder f η σ n) := by
  obtain ⟨χ, V, H, b⟩ := exists_boxData hf η σ hn (show 0 < 1 / n ^ 4 by positivity)
  obtain ⟨w, wt, wx, wxx, h⟩ := b.solve hn hσ
  exact ⟨⟨χ, V, H, w, wt, wx, wxx, b, h⟩⟩

namespace Cylinder

variable (b : Cylinder f η σ n)

/-- The approximation in log coordinates after division by the weight. -/
def value := ungauge f η σ b.w

/-- The accumulated cutoff until exit from `(-n,0)` or time `n`. -/
def duration (a : ℝ) (Y : ℝ → ℝ) := ∫ s in a..exitAt Y a n (-n) 0, b.χ (Y s)

/-- The stopped payoff for the approximate equation, including the potential error. -/
def reward (a : ℝ) (Y : ℝ → ℝ) :=
  payoff b.value (boxGenerator f η σ n b.χ b.V b.w) Y a (exitAt Y a n (-n) 0)

/-- For a continuous path started inside the box before the cap, the accumulated
cutoff lies between zero and the elapsed time. -/
theorem duration_bounds (hc : Continuous Y) (ha : a < n) (hy : Y a ∈ Ioo (-n) 0) :
    b.duration a Y ∈ Icc 0 (exitAt Y a n (-n) 0 - a) := by
  have he := (exitAt_mem ha.le Y (-n) 0).1
  have h (s) (hs : s ∈ Icc a (exitAt Y a n (-n) 0)) :=
    b.data.cutoff.2 (Y s) (through_exit hc ha hy hs)
  refine ⟨intervalIntegral.integral_nonneg he (fun s hs => (h s hs).1), ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) he
    ((b.data.cutoff.1.comp hc).intervalIntegrable ..) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun s hs => (h s hs).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
  exact hi

private theorem error_bound (hf : ContDiff ℝ 1 f) (hσ : 0 < σ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, |b.value t y| ≤ M)
    (hc : Continuous Y) (ha : 0 ≤ a) (hat : a < n) (hy : Y a ∈ Ioo (-n) 0) :
    |b.reward a Y - b.duration a Y| ≤ M / n ^ 3 := by
  let τ := exitAt Y a n (-n) 0
  let g := boxGenerator f η σ n b.χ b.V b.w
  have ht : τ ∈ Icc a n := exitAt_mem hat.le _ _ _
  have hz : b.value τ (Y τ) = 0 := by
    rw [value, ungauge, b.field.zero _ _ (exitAt_side hc hat hy), mul_zero]
  have inside (s) (hs : s ∈ Icc a τ) := through_exit hc hat hy hs
  have hg : ContinuousOn (fun s => g s (Y s)) (Icc a τ) :=
    (b.field.test b.data hf hσ ha).generator.comp (f := fun s => (s, Y s))
      (continuous_id.prodMk hc).continuousOn fun s hs =>
        ⟨⟨hs.1, hs.2.trans ht.2⟩, inside s hs⟩
  change |b.value τ (Y τ) - (∫ s in a..τ, g s (Y s)) - (∫ s in a..τ, b.χ (Y s))| ≤ _
  rw [hz, zero_sub, sub_eq_add_neg, ← neg_add, abs_neg,
    ← intervalIntegral.integral_add (g := fun s => b.χ (Y s))
      (hg.intervalIntegrable_of_Icc ht.1) ((b.data.cutoff.1.comp hc).intervalIntegrable ..),
    ← Real.norm_eq_abs]
  have hn := ha.trans_lt hat
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / n ^ 4 * M) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    apply (mul_le_mul_of_nonneg_left (show τ - a ≤ n by linarith [ht.2]) (by positivity)).trans
    exact le_of_eq (by field_simp)
  · rw [uIoc_of_le ht.1]
    intro s hs
    have hs' : s ∈ Icc 0 n := ⟨ha.trans hs.1.le, hs.2.trans ht.2⟩
    have hi := inside s ⟨hs.1.le, hs.2⟩
    unfold g boxGenerator
    rw [neg_add_cancel_comm, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (b.data.error _ hs' _ hi) (hb _ hs' _ hi) (abs_nonneg _) (by positivity)

variable [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
  (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
  (hInd : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
  (hf : ContDiff ℝ 1 f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hσ : 0 < σ)

include hW hWc hWF hInd hf hf0 hσ in
/-- On a probability space let the adapted pre-Brownian driver have continuous
paths and increments independent of the past. For `C¹` input nonnegative at
nonnegative times, positive noise, `0 ≤ a < n` and `-n < x < 0`, the reward along
the log path from `exp x` is integrable with expectation `value a x`. -/
theorem expectation (ha : 0 ≤ a) (hat : a < n) (hx : x ∈ Ioo (-n) 0) :
    Integrable (fun ω => b.reward a (logPath W f η σ a.toNNReal (exp x) ω)) P ∧
      (∫ ω, b.reward a (logPath W f η σ a.toNNReal (exp x) ω) ∂P) = b.value a x := by
  have hp := logPath_box hWc hWF hf.continuous hf0 (exp_pos x) η σ a.toNNReal n
  rw [coe_toNNReal _ ha, log_exp] at hp
  exact (b.field.test b.data hf hσ ha).stopped hW hWF hInd hp ha hat hx

include hW hWc hWF hInd hf hf0 hσ in
/-- Under the hypotheses of `expectation`, for `n ≥ 2` the absolute value of the
unweighted field on the closed box is at most `2n`. -/
theorem value_bound (hn : 2 ≤ n) : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, |b.value t y| ≤ 2 * n := by
  have hn' : 0 < n := by linarith
  have hc := (b.field.test b.data hf hσ le_rfl).value.abs
  obtain ⟨⟨a, x⟩, ⟨ha, hx⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hn'.le⟩, neg_nonpos.mpr hn'.le, le_rfl⟩ hc
  let M := |b.value a x|
  have hM : 0 ≤ M := abs_nonneg _
  have hb (t) (ht : t ∈ Icc 0 n) (y) (hy : y ∈ Icc (-n) 0) : |b.value t y| ≤ M :=
    hmax (show (t, y) ∈ Icc 0 n ×ˢ Icc (-n) 0 from ⟨ht, hy⟩)
  intro t ht y hy
  apply (hb t ht y hy).trans
  by_cases he : a = n ∨ x = -n ∨ x = 0
  · unfold M value ungauge
    rw [b.field.zero _ _ he, mul_zero, abs_zero]
    positivity
  have hat := ha.2.lt_of_ne fun h => he (.inl h)
  have hxi : x ∈ Ioo (-n) 0 := ⟨hx.1.lt_of_ne fun h => he (.inr (.inl h.symm)),
    hx.2.lt_of_ne fun h => he (.inr (.inr h))⟩
  have eq := (b.expectation hW hWc hWF hInd hf hf0 hσ ha.1 hat hxi).2
  let Y := logPath W f η σ a.toNNReal (exp x)
  have bound (ω) : ‖b.reward a (Y ω)‖ ≤ n + M / n ^ 3 := by
    have hy : Y ω a ∈ Ioo (-n) 0 := by
      have h := logPath_start W f η σ a.toNNReal (exp x) ω
      rw [coe_toNNReal _ ha.1, log_exp] at h
      rw [show Y ω a = x from h]
      exact hxi
    have hpath := (logPath_driven hWc hf.continuous hf0 (exp_pos x) η σ a.toNNReal
      n.toNNReal ω).path
    have hd := b.duration_bounds hpath hat hy
    have herr := b.error_bound hf hσ hM hb hpath ha.1 hat hy
    rw [Real.norm_eq_abs, abs_le]
    have ⟨h₁, h₂⟩ := abs_le.mp herr
    constructor <;> linarith [hd.1, hd.2, ha.1, (exitAt_mem hat.le (Y ω) (-n) 0).2]
  have hm := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ bound)
  rw [eq, Real.norm_eq_abs] at hm
  have hm' : M ≤ n + M / n ^ 3 := by simpa using hm
  have hcube : 2 ≤ n ^ 3 := hn.trans (le_self_pow₀ (by linarith) (by decide))
  have hl : M / n ^ 3 ≤ M / 2 := div_le_div_of_nonneg_left hM (by norm_num) hcube
  linarith

include hf hσ in
/-- For continuously differentiable input and positive noise, on a box with `n ≥ 2`
and `|value| ≤ 2n`, the stopped reward differs from the
accumulated cutoff by at most `1/n` on every continuous path started inside at
`0 ≤ a < n`. -/
theorem reward_error (hn : 2 ≤ n)
    (hb : ∀ t ∈ Icc 0 n, ∀ y ∈ Icc (-n) 0, |b.value t y| ≤ 2 * n)
    (hc : Continuous Y) (ha : 0 ≤ a) (hat : a < n) (hy : Y a ∈ Ioo (-n) 0) :
    |b.reward a Y - b.duration a Y| ≤ 1 / n := by
  have hn' : 0 < n := by linarith
  apply (b.error_bound hf hσ (by positivity) hb hc ha hat hy).trans
  field_simp
  linarith

end Cylinder

end

end Domains.Biology.CancerGenomics.DetectionDelay
