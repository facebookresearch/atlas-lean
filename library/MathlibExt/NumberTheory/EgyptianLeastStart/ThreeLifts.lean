/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.UniformLift
import Mathlib.Tactic.GCongr

/-!
# Three successive improvements to the height

A crude polynomial estimate suffices for the first lift. The next two use the
logarithmic estimate on the harmonic cost. In the second lift the extra powers of
the iterated logarithm can be absorbed into one power of the logarithm. In the
third lift we retain the explicit third power of the iterated logarithm.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Filter Real

private lemma crude_height {t U : ℕ} {x : ℝ} (hx : 1 ≤ x) (hU : (U : ℝ) ≤ x) :
    (height t U : ℝ) ≤ 8000000 * t * x ^ 2 := by
  have hlog := log_le_self (Nat.cast_nonneg U)
  calc
    _ ≤ _ := height_le t U
    _ ≤ 2000000 * (t : ℝ) * x * (4 * x) := by
      have : 0 ≤ log (U : ℝ) := log_natCast_nonneg _
      gcongr
      linarith
    _ = _ := by ring

private def Growth (k : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ U, Adequate (100 * t) U ∧ (height t U : ℝ) ≤ t * log t ^ k

private lemma first_lift : Growth 9 := by
  filter_upwards [uniform_lift, liftStart_le,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (8000000 * 11 * 1101 ^ 2))] with t hl hu h
  let u := liftStart t
  let L := log (t : ℝ)
  change (u : ℝ) ≤ 11 * L at hu
  change 8000000 * 11 * 1101 ^ 2 ≤ L at h
  have h1 : 1 ≤ L := by linarith only [h]
  have hU : (↑(100 * u + 1) : ℝ) ≤ 1101 * L := by push_cast; linarith only [h1, hu]
  let V := height u (100 * u + 1)
  have hv : (V : ℝ) ≤ L ^ 4 := by
    calc
      _ ≤ 8000000 * u * (1101 * L) ^ 2 := crude_height (by linarith only [h1]) hU
      _ ≤ 8000000 * (11 * L) * (1101 * L) ^ 2 := by gcongr
      _ = (8000000 * 11 * 1101 ^ 2) * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := by gcongr
      _ = L ^ 4 := by ring
  refine ⟨V, hl _ (adequate_initial _), ?_⟩
  have h8 : 8000000 ≤ L := by linarith only [h]
  calc
    _ ≤ 8000000 * t * (L ^ 4) ^ 2 := crude_height (one_le_pow₀ h1) hv
    _ ≤ L * t * (L ^ 4) ^ 2 := by gcongr
    _ = t * L ^ 9 := by ring

private lemma improve_growth {k : ℕ} (h : Growth k) :
    ∀ᶠ t : ℕ in atTop, ∃ U, Adequate (100 * t) U ∧
      (height t U : ℝ) ≤ (110000000 * 2 ^ k) * t * log t * log (log t) ^ (k + 1) := by
  have hlog : Tendsto (fun t : ℕ => log (t : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_lift, liftStart_le, tendsto_liftStart.eventually h,
    tendsto_liftStart.eventually (eventually_gt_atTop 0),
    hlog.eventually (eventually_ge_atTop 11),
    (tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 1),
    hlog.eventually (scaled_log_pow_le (11 * 2 ^ k) k)] with t hl hu hv hu' hL hJ hpow
  let u := liftStart t
  let L := log (t : ℝ)
  let J := log L
  change (u : ℝ) ≤ 11 * L at hu
  change 11 ≤ L at hL
  change 1 ≤ J at hJ
  change 11 * 2 ^ k * J ^ k ≤ L at hpow
  obtain ⟨V, ha, hv⟩ := hv
  let U := height u V
  have hU := hl _ ha
  refine ⟨U, hU, ?_⟩
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu'
  have hL0 : 0 < L := by linarith only [hL]
  have hJ0 : 0 < J := by linarith only [hJ]
  have hu2 : (u : ℝ) ≤ L ^ 2 := hu.trans (by rw [sq]; gcongr)
  have hlu : log (u : ℝ) ≤ 2 * J := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hu0 hu2
  have hB : (U : ℝ) ≤ 11 * L * (2 * J) ^ k := by
    refine hv.trans ?_
    have := log_natCast_nonneg u
    change (u : ℝ) * log u ^ k ≤ _
    gcongr
  have hB' : (U : ℝ) ≤ L ^ 2 := by
    calc
      _ ≤ _ := hB
      _ = (11 * 2 ^ k * J ^ k) * L := by rw [mul_pow]; ring
      _ ≤ L * L := by gcongr
      _ = _ := (sq _).symm
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU.1
  have hlogU : log (U : ℝ) ≤ 2 * J := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hU0 hB'
  have hcost : 3 + log (U : ℝ) ≤ 5 * J := by linarith only [hlogU, hJ]
  calc
    _ ≤ _ := height_le t U
    _ ≤ 2000000 * (t : ℝ) * (11 * L * (2 * J) ^ k) * (5 * J) := by
      have := log_natCast_nonneg U
      gcongr
    _ = 110000000 * 2 ^ k * (t : ℝ) * L * J ^ (k + 1) := by rw [mul_pow]; ring

private lemma second_lift : Growth 2 := by
  filter_upwards [improve_growth first_lift,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (scaled_log_pow_le (110000000 * 2 ^ 9) (9 + 1))] with t h hpow
  obtain ⟨U, ha, hb⟩ := h
  refine ⟨U, ha, hb.trans ?_⟩
  have hlog := log_natCast_nonneg t
  change 110000000 * 2 ^ 9 * log (log (t : ℝ)) ^ (9 + 1) ≤ log t at hpow
  calc
    _ = (t : ℝ) * log t * (110000000 * 2 ^ 9 * log (log t) ^ (9 + 1)) := by ring
    _ ≤ (t : ℝ) * log t * log t := by gcongr
    _ = _ := by ring

/-- For every sufficiently large natural start `t` there is a positive bound `U`
covering all odd primes through `100t`, with height at most
`440000000 t log t (log log t)^3`. -/
theorem three_lifts : ∀ᶠ t : ℕ in atTop, ∃ U, Adequate (100 * t) U ∧
    (height t U : ℝ) ≤ 440000000 * t * log t * log (log t) ^ 3 := by
  simpa only [show (110000000 : ℝ) * 2 ^ 2 = 440000000 by norm_num] using
    improve_growth second_lift

end MathlibExt.NumberTheory.EgyptianLeastStart
