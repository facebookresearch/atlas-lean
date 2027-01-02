/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.StoppedBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Detection as a limit of capped log exits

On a positive continuous path started below the detection level, every compact interval
strictly before detection lies inside all sufficiently large log boxes. Their capped
durations increase to the strict-after-start delay, also when it is infinite.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η x : ℝ} {a : ℝ≥0}

/-- With an adapted driver with continuous paths and continuous input nonnegative
at nonnegative times, the log path from any positive initial value gives the adapted
driven family on each finite box, with common starting value `log x`. -/
theorem logPath_box (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a : ℝ≥0) (T : ℝ) :
    BoxPaths F W a T σ (log x) (logDrift f η σ) (logPath W f η σ a x) := by
  exact ⟨logPath_driven hWc hf hf0 hx η σ a T.toNNReal,
    fun s _ => logPath_adapted hWc hWF hf η σ a x s, logPath_start W f η σ a x⟩

/-- The time from `a` to the first exit of `Y` from `(-n,0)`, capped at time `n`,
written as an extended nonnegative number. Caps below `a` give zero. -/
def boxDuration (Y : ℝ → ℝ) (a : ℝ≥0) (n : ℕ) :=
  ENNReal.ofReal (exitAt Y a n (-(n : ℝ)) 0 - a)

/-- The box durations of a continuous path are monotone in the box index. -/
theorem boxDuration_mono {Y : ℝ → ℝ} (hc : Continuous Y) (a : ℝ≥0) :
    Monotone (boxDuration Y a) := by
  intro n m hnm
  have hn : (n : ℝ) ≤ m := by exact_mod_cast hnm
  by_cases ha : (a : ℝ) ≤ n
  · apply ENNReal.ofReal_le_ofReal
    have he := exitAt_mono (l := -(n : ℝ)) (l' := -(m : ℝ)) (r := 0) (r' := 0)
      hc ha hn (neg_le_neg hn) le_rfl
    linarith
  · have he : exitAt Y a n (-(n : ℝ)) 0 ≤ n := hittingBtwn_le _
    rw [boxDuration, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (he.trans (le_of_not_ge ha)))]
    exact zero_le

/-- The capped durations are measurable when the continuous path family is adapted at
each nonnegative time. -/
theorem boxDuration_measurable {X : Ω → ℝ → ℝ} (hc : ∀ ω, Continuous (X ω))
    (hm : ∀ s ≥ 0, Measurable[F s.toNNReal] (fun ω => X ω s)) (a : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => boxDuration (X ω) a n) := by
  by_cases ha : (a : ℝ) ≤ n
  · exact ((exitAt_measurable hc (fun s hs => hm s (a.coe_nonneg.trans hs.1)) ha
      (-(n : ℝ)) 0).sub_const (a : ℝ)).ennreal_ofReal
  · have he (ω) : boxDuration (X ω) a n = 0 := by
      have h : exitAt (X ω) a n (-(n : ℝ)) 0 ≤ n := hittingBtwn_le _
      exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (h.trans (le_of_not_ge ha)))
    simp_rw [he]
    exact measurable_const

/-- For a path `Y` whose exponential agrees with `C` at nonnegative times, the
capped exit from `(l,0)` occurs no later in elapsed time than the strict-after-start
detection delay at the given outcome. -/
theorem logExit_le_delay {C : ℝ≥0 → Ω → ℝ} {Y : ℝ → ℝ} {ω : Ω}
    (he : ∀ s : ℝ≥0, exp (Y s) = C s ω) (a : ℝ≥0) (T l : ℝ) :
    ENNReal.ofReal (exitAt Y a T l 0 - a) ≤ detectionDelay C a ω := by
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hh : exitAt Y a T l 0 ≤ s := by
    rcases le_total (s : ℝ) T with ht|ht
    · have h₀ : 0 ≤ Y s := by
        apply Real.exp_le_exp.mp
        rw [exp_zero, he]
        exact hs.2
      exact exitAt_le ⟨NNReal.coe_le_coe.mpr hs.1.le, ht⟩ (fun h => h.2.not_ge h₀)
    · exact le_trans (show exitAt Y a T l 0 ≤ T from hittingBtwn_le _) ht
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hs.1.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If a nonnegative duration is strictly below the delay, the log path stays negative
through that entire interval. The initial level is assumed strictly below one. -/
theorem negative_before_delay {C : ℝ≥0 → Ω → ℝ} {Y : ℝ → ℝ} {ω : Ω}
    (he : ∀ s : ℝ≥0, exp (Y s) = C s ω) (ha : Y a < 0)
    {d : ℝ≥0} (hd : (d : ℝ≥0∞) < detectionDelay C a ω) :
    ∀ t ∈ Icc (a : ℝ) ((a : ℝ) + d), Y t < 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h]
  have ht₀ := a.coe_nonneg.trans h.le
  have hsa : a < t.toNNReal := by rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht₀]
  by_contra! hY
  have hh : 1 ≤ C t.toNNReal ω := by
    rw [← he, Real.coe_toNNReal _ ht₀, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hY
  have he' : detectionDelay C a ω ≤ ((t.toNNReal - a : ℝ≥0) : ℝ≥0∞) :=
    iInf_le_of_le t.toNNReal (iInf_le_of_le ⟨hsa, hh⟩ le_rfl)
  apply hd.not_ge (he'.trans _)
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_sub hsa.le, Real.coe_toNNReal _ ht₀]
  linarith [ht.2]

/-- For a continuous log path with `Y a < 0`, the supremum of the capped durations
is the detection delay of the corresponding positive process at the given outcome. -/
theorem delay_eq_iSup {C : ℝ≥0 → Ω → ℝ} {Y : ℝ → ℝ} {ω : Ω}
    (hc : Continuous Y) (he : ∀ s : ℝ≥0, exp (Y s) = C s ω) (ha : Y a < 0) :
    detectionDelay C a ω = ⨆ n, boxDuration Y a n := by
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt ?_)
    (iSup_le fun n => logExit_le_delay he a n (-(n : ℝ)))
  intro d hd
  have h := negative_before_delay he ha hd
  have h₀ : (a : ℝ) ≤ (a : ℝ) + d := le_add_of_nonneg_right d.coe_nonneg
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h₀) hc.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((a : ℝ) + d) (-Y s))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have he' : (a : ℝ) + d < exitAt Y a n (-(n : ℝ)) 0 := by
    rw [lt_exitAt_iff hc ⟨h₀, hn₁⟩]
    exact fun t ht => ⟨lt_of_lt_of_le (by linarith) (hmin ht), h t ht⟩
  apply le_iSup_of_le n
  rw [boxDuration, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For input nonnegative on `[0,∞)` and `x > 0`, exponentiating the log path at
nonnegative times recovers the explicit process. -/
theorem exp_logPath (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x)
    (W : ℝ≥0 → Ω → ℝ) (η σ : ℝ) (a : ℝ≥0) (ω : Ω) (s : ℝ≥0) :
    exp (logPath W f η σ a x ω s) = started W f η σ a x s ω := by
  rw [logPath, Real.toNNReal_coe, Real.exp_log (started_pos hf0 hx W η σ a s ω)]

/-- For an adapted driver with continuous paths, continuous input nonnegative on
`[0,∞)` and `0 < x < 1`, the delay of the started process is measurable. -/
theorem started_delay_measurable (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hf : Continuous f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : x ∈ Ioo (0 : ℝ) 1)
    (η σ : ℝ) (a : ℝ≥0) : Measurable (detectionDelay (started W f η σ a x) a) := by
  let Y := logPath W f η σ a x
  have hc (ω) : Continuous (Y ω) := (logPath_driven hWc hf hf0 hx.1 η σ a a ω).path
  have he (ω) : detectionDelay (started W f η σ a x) a ω = ⨆ n, boxDuration (Y ω) a n := by
    exact delay_eq_iSup (hc ω) (exp_logPath hf0 hx.1 W η σ a ω)
      (by rw [show Y ω a = log x from logPath_start ..]; exact Real.log_neg hx.1 hx.2)
  rw [show detectionDelay (started W f η σ a x) a = _ from funext he]
  exact Measurable.iSup (fun n => boxDuration_measurable hc
    (fun s _ => logPath_adapted hWc hWF hf η σ a x s) a n)

end

end Domains.Biology.CancerGenomics.DetectionDelay
