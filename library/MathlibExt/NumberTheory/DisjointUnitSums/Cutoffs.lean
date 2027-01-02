/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Choosing the cutoffs

Fix a small positive `η` before increasing `N`. Use the integer parts of
`N^η`, `N^(1-η)` and `√(log N)` for `X`, `Y` and `T`, respectively.
The supply exponent can be chosen smaller than `η/2` independently of
`N`. For `0 < η < 1/10` the construction eventually gives at least
`⌊(1-5η) log N⌋` disjoint sums.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset Filter Real DisjointUnitSumsCountErdosProblem296Wanted

variable {η σ : ℝ} {N T : ℕ}

private theorem small_exponent (hη : 0 < η) (h : η < 1 / 10) :
    ∃ σ : ℝ, 0 < σ ∧ σ < η / 2 ∧ ∀ᶠ T : ℕ in atTop, Supply σ T := by
  obtain ⟨r, hr⟩ := exists_nat_gt (4 / η)
  have hr' : (0 : ℝ) < r := (by positivity : (0 : ℝ) < 4 / η).trans hr
  have hr₀ : 1 ≤ r := Nat.cast_pos.mp hr'
  let δ : ℝ := 4 / 9 / r
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * r = 4 / 9 := div_mul_cancel₀ _ hr'.ne'
  have hs : 4 * δ < η / 2 := by
    apply lt_of_mul_lt_mul_right _ hr'.le
    linarith [(div_lt_iff₀ hη).mp hr]
  exact ⟨4 * δ, by positivity, hs, supply_of_exponent hr₀ hd he (by linarith)⟩

private def cutoff (N : ℕ) : ℕ := ⌊√(log N)⌋₊

private theorem cutoff_grows : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private theorem cutoff_bounds (ht : 10 ≤ cutoff N) (hl : 0 ≤ log N) :
    (cutoff N : ℝ) ^ 2 ≤ log N ∧ 1 + log N ≤ (cutoff N : ℝ) ^ 3 := by
  let t : ℝ := cutoff N
  have ht' : 10 ≤ t := by unfold t; exact_mod_cast ht
  have hl₁ : t ≤ √(log N) := Nat.floor_le (by positivity)
  have hl₂ : √(log N) < t + 1 := Nat.lt_floor_add_one _
  refine ⟨(le_sqrt (by linarith : 0 ≤ t) hl).mp hl₁, ?_⟩
  have hu := (sqrt_le_left (by linarith : 0 ≤ t + 1)).mp hl₂.le
  change 1 + log N ≤ t ^ 3
  nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]

private theorem last_bound : ∀ᶠ T : ℕ in atTop,
    ∀ N : ℕ, 0 < N → (T : ℝ) ^ 2 ≤ log N → T ^ 7 * T.factorial ≤ N := by
  have h := isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 7, tendsto_natCast_atTop_atTop.eventually h] with T ht hh
  intro N hn hl
  have ht' : (7 : ℝ) ≤ T := by exact_mod_cast ht
  have h₁ : (1 : ℝ) ≤ T := by linarith
  change ‖log T‖ ≤ (1 : ℝ) / 2 * ‖(T : ℝ)‖ at hh
  rw [Real.norm_of_nonneg (log_nonneg h₁), Real.norm_of_nonneg (by positivity)] at hh
  refine (Nat.mul_le_mul_left _ (Nat.factorial_le_pow T)).trans ?_
  rw [← pow_add]
  have ht₀ : 0 < T := by omega
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow, ← log_le_log_iff (by positivity) (by positivity), log_pow, Nat.cast_add]
  norm_num
  refine le_trans ?_ hl
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 7 + T)]

private theorem power_bound (hη : 0 < η) : ∀ᶠ N : ℕ in atTop,
    (cutoff N : ℝ) ^ 25 ≤ (N : ℝ) ^ (η / 2) := by
  have h := (isLittleO_log_rpow_atTop (by positivity : 0 < η / 50)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, cutoff_grows.eventually
    (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with N hh ht hl
  have ht' : (1 : ℝ) ≤ cutoff N := by exact_mod_cast (show 1 ≤ cutoff N by omega)
  have hl₀ : 0 ≤ log N := zero_le_one.trans hl
  have hc := (le_self_pow₀ ht' (by decide : 2 ≠ 0)).trans (cutoff_bounds ht hl₀).1
  rw [Real.norm_of_nonneg hl₀, Real.norm_of_nonneg (by positivity), one_mul] at hh
  rw [show η / 2 = η / 50 * ((25 : ℕ) : ℝ) by norm_num; ring,
    rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (hc.trans hh) _

private theorem budget_eventually (hη : 0 < η) (h : η < 1 / 10)
    (hs : 0 < σ) (hs' : σ < η / 2) (hc : ∀ᶠ T : ℕ in atTop, Supply σ T) :
    ∀ᶠ N : ℕ in atTop,
      Budget N ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (1 - η)⌋₊ (cutoff N) σ := by
  filter_upwards [eventually_ge_atTop 1, cutoff_grows.eventually (eventually_ge_atTop 10),
    cutoff_grows.eventually last_bound, cutoff_grows.eventually hc, power_bound hη]
    with N hn ht hf hsup hp
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn'
  have ht' : (1 : ℝ) ≤ cutoff N := by exact_mod_cast (show 1 ≤ cutoff N by omega)
  have hb := cutoff_bounds ht (log_nonneg hn')
  have reach {a : ℝ} (ha : η / 2 ≤ a) {m : ℕ} (hm : m ≤ 25) :
      cutoff N ^ m ≤ ⌊(N : ℝ) ^ a⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ ht' hm).trans
      (hp.trans (rpow_le_rpow_of_exponent_le hn' ha))
  refine ⟨ht, reach (by linarith) (by decide), ?_, ?_, hs, ?_, hf N hn hb.1,
    (harmonic_le_one_add_log N).trans hb.2, hsup⟩
  · simpa only [pow_one] using reach (by linarith : η / 2 ≤ 1 - η) (by decide : 1 ≤ 25)
  · have hle := rpow_le_rpow_of_exponent_le hn' (by linarith : 1 - η ≤ 1)
    rw [rpow_one] at hle
    exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast _)
  · calc
      _ ≤ (N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
        have hy := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (1 - η))
        have hs₀ := rpow_le_rpow_of_exponent_le hn' hs'.le
        gcongr
      _ = N := by
        rw [← rpow_add hn₀, ← rpow_add hn₀, show 1 - η + η / 2 + η / 2 = 1 by ring,
          rpow_one]

private theorem thresholds (hn : 0 < N) (h : η < 1 / 10) :
    let X := ⌊(N : ℝ) ^ η⌋₊
    let Y := ⌊(N : ℝ) ^ (1 - η)⌋₊
    N < (Y + 1) ^ 2 ∧ N < (Y + 1) * (X + 1) := by
  intro X Y
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < N := by positivity
  have hxy : X ≤ Y := Nat.floor_mono
    (rpow_le_rpow_of_exponent_le hn' (by linarith : η ≤ 1 - η))
  have hs : N < (Y + 1) * (X + 1) := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    calc
      (N : ℝ) = (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η := by
        rw [← rpow_add hn₀, sub_add_cancel, rpow_one]
      _ < ((Y : ℝ) + 1) * (N : ℝ) ^ η :=
        mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
      _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by positivity)
  exact ⟨hs.trans_le (by rw [sq]; gcongr), hs⟩

private theorem ample {R : Finset ℕ} (hR : weight R ≤ η)
    (hη : 0 < η) (h : η < 1 / 10) (hn : 0 < N) (hl : 4 ≤ η * log N) :
    (1 - 5 * η) * log N ≤ weight (stock R ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (1 - η)⌋₊ N) := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hy := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - η) by
    rw [Nat.cast_one]
    exact one_le_rpow hn' (by linarith))
  obtain ⟨h₁, h₂⟩ := thresholds hn h
  have hb := stock_bound R hn hy h₁ h₂
  have hx := harmonic_floor_le_one_add_log _ (one_le_rpow hn' hη.le)
  rw [log_rpow (by positivity)] at hx
  have hu := mul_le_mul hR (harmonic_le_one_add_log N)
    (show (0 : ℝ) ≤ harmonic N by rw [harmonic_eq_sum_Icc]; positivity) hη.le
  have hd := log_le_harmonic_floor _ (Nat.cast_nonneg N)
  rw [Nat.floor_natCast] at hd
  linarith only [hd, hu, hx, hb, hl, h]

/-- For every real `0 < η < 1/10` and every sufficiently large natural
`N`, there are `⌊(1 - 5η) log N⌋` pairwise disjoint subsets of `{1, …, N}`
with reciprocal sum one each. -/
theorem many_sums (hη : 0 < η) (h : η < 1 / 10) :
    ∀ᶠ N : ℕ in atTop, HasDisjointUnitSums N ⌊(1 - 5 * η) * log N⌋₊ := by
  obtain ⟨σ, hs, hs', hc⟩ := small_exponent hη h
  filter_upwards [eventually_ge_atTop 1, budget_eventually hη h hs hs' hc,
    cutoff_grows.eventually (labels_exist hη),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 / η))]
    with N hn hb hl hw
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hh := log_nonneg hn'
  have hx := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - 5 * η) hh)
  have hk : ⌊(1 - 5 * η) * log N⌋₊ ≤ cutoff N ^ 3 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    exact hx.trans (le_trans (by nlinarith) (cutoff_bounds hb.ht hh).2)
  obtain ⟨L, hL⟩ := hl _ hk
  exact hb.construct L (hx.trans (ample hL hη h hn ((div_le_iff₀' hη).mp hw)))

end MathlibExt.NumberTheory.DisjointUnitSums
