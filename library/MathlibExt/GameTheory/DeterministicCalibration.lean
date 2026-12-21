/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Calibration
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Deterministic calibration against a threshold adversary

An adversary that knows the current forecast can choose a binary outcome at distance at least
`1/2` from it. Since it always chooses the same outcome within a forecast bucket, the squared
calibration score is the mean of the squared round errors. Its lower bound `1/4` is attained
exactly when all forecasts are `1/2`. With the strict threshold, the bucketed `ℓ₁` error is
similarly the mean of the absolute round errors and is at least `1/2`.

These are pathwise results, so they also apply when a deterministic forecaster selects each
forecast using the past outcomes. They do not describe an adversary that cannot see the current
realized forecast of a randomized forecaster.

For forecasts in a finite set `P`, `mul_l1CalibrationError_eq_sum` writes `T` times the bucketed
`ℓ₁` error over `T` rounds as `∑_{p ∈ P} |m_p - p n_p|`, where `n_p` is the number of rounds with
forecast `p` and `m_p` the number of those with outcome `true`.

## References

* D. P. Foster and R. V. Vohra, *Asymptotic calibration*, Biometrika 85(2) (1998), 379–390,
  §§2–3, <https://deanfoster.net/research/calibration.pdf>. See their discussion of the
  deterministic impossibility results of Oakes and Dawid.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DeterministicCalibration

open Finset

open Classical in
/-- The squared calibration score for real forecasts and binary outcomes over `t` rounds.
Each distinct forecast contributes its squared deviation from the bucket's frequency of `true`,
weighted by the fraction of rounds in that bucket. The score of an empty sequence is zero. -/
noncomputable def realCalibrationScore {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  ∑ p ∈ univ.image f,
    ((#{s | f s = p ∧ x s = true} : ℝ) / #{s | f s = p} - p) ^ 2 * #{s | f s = p} / t

open Classical in
/-- Bucketed `ℓ₁` calibration error for real forecasts and binary outcomes: sum the signed
round errors within each distinct forecast bucket, then sum their absolute values and divide
by the horizon. The error of an empty sequence is zero. -/
noncomputable def l1CalibrationError {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  (∑ p ∈ univ.image f, |∑ s ∈ univ with f s = p, ((if x s then (1 : ℝ) else 0) - p)|) / t

/-- The squared-score adversary returns `true` precisely for forecasts at or below `1/2`. -/
noncomputable def thresholdOutcome (p : ℝ) : Bool := decide (p ≤ 1 / 2)

/-- The `ℓ₁` adversary returns `true` precisely for forecasts strictly below `1/2`. -/
noncomputable def strictThresholdOutcome (p : ℝ) : Bool := decide (p < 1 / 2)

/-- On the grid `0, 1/k, …, 1`, the real-forecast score agrees with the existing grid score
for every binary outcome sequence. Unused grid points contribute zero. -/
theorem realCalibrationScore_eq_calibrationScore {k t : ℕ} [NeZero k] [NeZero t]
    (f : Fin t → Fin (k + 1)) (x : Fin t → Bool) :
    realCalibrationScore (fun s => (f s : ℝ) / k) x = CalibrationWanted.calibrationScore f x := by
  classical
  let grid : Fin (k + 1) → ℝ := fun i => (i : ℝ) / k
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hgrid : Function.Injective grid := by
    intro i j hij
    apply Fin.ext
    have h : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hk).mp hij
    exact_mod_cast h
  change realCalibrationScore (grid ∘ f) x = _
  unfold realCalibrationScore CalibrationWanted.calibrationScore
  rw [← image_image, sum_image hgrid.injOn]
  simp only [Function.comp_apply, hgrid.eq_iff]
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  have hempty : (univ.filter fun s => f s = i) = ∅ :=
    filter_eq_empty_iff.mpr fun s hs h => hi (mem_image.mpr ⟨s, hs, h⟩)
  simp [hempty]

/-- **The bucketed $\ell_1$ calibration error over a set of allowed forecasts.** For real
forecasts $p_t$ in a finite set $P$ and bits $y_t \in \{0, 1\}$ in the rounds $t < T$, $T$ times
the $\ell_1$ calibration error
$\frac{1}{T} \sum_{v} \big| \sum_{t < T,\ p_t = v} (y_t - v) \big|$ (the outer sum over the
distinct forecasts $v$ that occur) equals $\sum_{v \in P} |m_v - v n_v|$, where $n_v$ is the
number of rounds $t$ with $p_t = v$ and $m_v$ the number of those with $y_t = 1$.

Source: derived here. The right side is the calibration error, with forecasts in a finite set,
of [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*
(§1.1)][qiao2021sidestepping]. -/
theorem mul_l1CalibrationError_eq_sum {T : ℕ} (P : Finset ℝ) {p : Fin T → ℝ}
    (hp : ∀ t, p t ∈ P) (y : Fin T → Bool) :
    T * l1CalibrationError p y =
      ∑ v ∈ P, |(#{t | p t = v ∧ y t = true} : ℝ) - v * #{t | p t = v}| := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hsum (v : ℝ) : ∑ s ∈ univ with p s = v, ((if y s then (1 : ℝ) else 0) - v) =
      (#{t | p t = v ∧ y t = true} : ℝ) - v * #{t | p t = v} := by
    rw [sum_sub_distrib, sum_boole, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [l1CalibrationError, mul_div_cancel₀ _ (by positivity)]
  simp only [hsum]
  refine sum_subset (fun v hv ↦ ?_) fun v _ hv ↦ ?_
  · obtain ⟨t, -, rfl⟩ := mem_image.mp hv
    exact hp t
  · have hempty (q : Fin T → Prop) [DecidablePred q] (hq : ∀ t, q t → p t = v) :
        (univ.filter q) = ∅ :=
      filter_eq_empty_iff.mpr fun t _ ht ↦ hv (mem_image.mpr ⟨t, mem_univ t, hq t ht⟩)
    rw [hempty _ fun t ht ↦ ht.1, hempty _ fun t ht ↦ ht]
    simp

private theorem realCalibrationScore_comp {t : ℕ} (f : Fin t → ℝ) (g : ℝ → Bool) :
    realCalibrationScore f (g ∘ f) =
      (∑ s, ((if g (f s) then (1 : ℝ) else 0) - f s) ^ 2) / t := by
  classical
  rw [realCalibrationScore, ← sum_div]
  congr 1
  rw [← sum_fiberwise_of_maps_to' (fun s hs => mem_image_of_mem f hs)
    (fun p => ((if g p then (1 : ℝ) else 0) - p) ^ 2)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨s, _, rfl⟩ := mem_image.mp hp
  have hn : (#{r | f r = f s} : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr ⟨s, by simp⟩
  have hb (r : Fin t) : (f r = f s ∧ g (f r) = true) ↔ (f r = f s ∧ g (f s) = true) := by
    by_cases h : f r = f s <;> simp [h]
  simp only [Function.comp_apply, hb, sum_const, nsmul_eq_mul]
  cases g (f s) <;> simp [hn, mul_comm]

private theorem l1CalibrationError_comp {t : ℕ} (f : Fin t → ℝ) (g : ℝ → Bool) :
    l1CalibrationError f (g ∘ f) = (∑ s, |(if g (f s) then (1 : ℝ) else 0) - f s|) / t := by
  classical
  rw [l1CalibrationError]
  congr 1
  rw [← sum_fiberwise_of_maps_to' (fun s hs => mem_image_of_mem f hs)
    (fun p => |(if g p then (1 : ℝ) else 0) - p|)]
  refine sum_congr rfl fun p _ => ?_
  have hb : (∑ s ∈ univ with f s = p, ((if (g ∘ f) s then (1 : ℝ) else 0) - p)) =
      ∑ s ∈ univ with f s = p, ((if g p then (1 : ℝ) else 0) - p) := by
    refine sum_congr rfl fun s hs => ?_
    rw [Function.comp_apply, (mem_filter.mp hs).2]
  rw [hb]
  simp only [sum_const, nsmul_eq_mul, abs_mul, Nat.abs_cast]

private theorem sq_threshold_error (p : ℝ) :
    let loss := ((if thresholdOutcome p then (1 : ℝ) else 0) - p) ^ 2
    1 / 4 ≤ loss ∧ (loss = 1 / 4 ↔ p = 1 / 2) := by
  dsimp
  have hsq := sq_nonneg (p - 1 / 2)
  by_cases hp : p ≤ 1 / 2
  · simp only [thresholdOutcome, decide_eq_true_eq, hp, ite_true]
    refine ⟨by nlinarith, ⟨fun h => ?_, fun h => by norm_num [h]⟩⟩
    by_contra! hne
    have hlt := lt_of_le_of_ne hp hne
    nlinarith
  · have hlt := lt_of_not_ge hp
    simp only [thresholdOutcome, decide_eq_true_eq, hp, ite_false, zero_sub, neg_sq]
    refine ⟨by nlinarith, ⟨fun h => ?_, fun h => by norm_num [h]⟩⟩
    nlinarith

/-- On every positive horizon the squared calibration score against outcomes `true` exactly
when the current forecast is at most `1/2` is at least `1/4`, with equality if and only if all
forecasts are `1/2`. This holds even for forecasts outside `[0, 1]`. -/
theorem realCalibrationScore_threshold_lower_bound {t : ℕ} [NeZero t] (f : Fin t → ℝ) :
    1 / 4 ≤ realCalibrationScore f (thresholdOutcome ∘ f) ∧
      (realCalibrationScore f (thresholdOutcome ∘ f) = 1 / 4 ↔ ∀ s, f s = 1 / 2) := by
  rw [realCalibrationScore_comp]
  let loss : ℝ → ℝ := fun p => ((if thresholdOutcome p then (1 : ℝ) else 0) - p) ^ 2
  change (1 / 4 ≤ (∑ s, loss (f s)) / t) ∧
    ((∑ s, loss (f s)) / t = 1 / 4 ↔ ∀ s, f s = 1 / 2)
  have ht : (0 : ℝ) < t := Nat.cast_pos.2 (NeZero.pos t)
  have hbase : (∑ _s : Fin t, (1 / 4 : ℝ)) = (1 / 4 : ℝ) * t := by simp [mul_comm]
  have hle (s : Fin t) (_ : s ∈ univ) : 1 / 4 ≤ loss (f s) := (sq_threshold_error (f s)).1
  constructor
  · rw [le_div_iff₀ ht, ← hbase]
    exact sum_le_sum hle
  · rw [div_eq_iff ht.ne', ← hbase, Eq.comm, sum_eq_sum_iff_of_le hle]
    exact ⟨fun h s => (sq_threshold_error (f s)).2.mp (h s (mem_univ s)).symm,
      fun h s _ => ((sq_threshold_error (f s)).2.mpr (h s)).symm⟩

/-- On every positive horizon the bucketed `ℓ₁` calibration error for real forecasts is at least
`1/2` against the adversary returning `true` exactly when the current forecast is strictly below
`1/2`. Forecasts need not lie in `[0, 1]`. -/
theorem half_le_l1CalibrationError_strictThreshold {t : ℕ} [NeZero t] (f : Fin t → ℝ) :
    1 / 2 ≤ l1CalibrationError f (strictThresholdOutcome ∘ f) := by
  rw [l1CalibrationError_comp, le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos t)),
    ← show (∑ _s : Fin t, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * t by simp [mul_comm]]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : f s < 1 / 2
  · simp only [strictThresholdOutcome, decide_eq_true_eq, hs, ite_true]
    exact (by linarith : (1 : ℝ) / 2 ≤ 1 - f s).trans (le_abs_self _)
  · have hs' : 1 / 2 ≤ f s := le_of_not_gt hs
    simpa only [strictThresholdOutcome, decide_eq_true_eq, hs, ite_false, zero_sub, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ f s)] using hs'

end MathlibExt.GameTheory.DeterministicCalibration
