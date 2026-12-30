/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.CoverLength
public import MathlibExt.NumberTheory.GapCover.ZeroClasses
import MathlibExt.NumberTheory.GapCover.CoverBudget
import MathlibExt.NumberTheory.GapCover.CoverSamples
import MathlibExt.NumberTheory.GapCover.JointScales
import Mathlib.Tactic

/-!
# Long intervals covered by one class per prime

First choose a score gain and an exceptional fraction using the survival
bound. Once the number of shifts is fixed, choose the accuracy for joint
survival. All remaining conditions then hold for sufficiently large `R`.
-/

open Filter

namespace MathlibExt.NumberTheory.GapCover

private lemma choose_error {A : ℝ} {k : ℕ} (ha : 0 < A) (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 16 * ε ≤ 1 / A ∧ 8 * ε * k ≤ 1 := by
  let ε := min 1 (min (1 / A / 16) (1 / (8 * k : ℝ)))
  have he₁ : ε ≤ 1 / A / 16 := (min_le_right ..).trans (min_le_left ..)
  have he₂ : ε ≤ 1 / (8 * k : ℝ) := (min_le_right ..).trans (min_le_right ..)
  exact ⟨ε, by unfold ε; positivity, min_le_left .., by linarith,
    by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).mp he₂]⟩

/-- For every fixed positive `C` and every sufficiently large natural `R`,
one class for each prime up to `10000 R¹⁰⁰` covers all positive integers
through `coverLength C R`. -/
public theorem eventually_intervalCover {C : ℝ} (hC : 0 < C) :
    ∀ᶠ R : ℕ in atTop, IntervalCover (10000 * R ^ 100) (coverLength C R) := by
  obtain ⟨M, hm, hs⟩ := eventually_siftBounds
  have hM : 0 < M := by linarith
  let A := 3000 * M ^ 2 * (C + 1)
  have hA : 0 < A := by unfold A; positivity
  let D := A + 1
  have hd : A ≤ D := le_add_of_nonneg_right zero_le_one
  have hD : 1 ≤ D := le_add_of_nonneg_left hA.le
  obtain ⟨k, w, hk, -, hb⟩ := cover_samples (by positivity : 0 < 640 * D * A)
    (by positivity : 0 < 1 / A)
  obtain ⟨ε, he, he', he₁, he₂⟩ := choose_error hA hk
  let H := targetFactor k w
  have hH : 1 ≤ H := Nat.mul_pos (by decide) (Nat.mul_pos hk (primorial_pos w))
  filter_upwards [eventually_rangeCounts, hs, hb, eventually_lengthBounds hC A H,
    eventually_jointLaw k he he', eventually_neighbors k hM he] with R hc hs' hb' hl hj hn
  let y := coverLength C R
  have hr : 0 < R := zero_lt_one.trans hc.pos
  have hy : R ^ 100 ≤ y := (Nat.le_mul_of_pos_left _ hH).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans hl.lower)
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  obtain ⟨hshape, b, hbox⟩ := hb' y hl.lower hl.upper
  obtain ⟨ht, hu⟩ := cover_budget hc hm hs' hC rfl hH hl hd he.le he₁ he₂
  obtain ⟨a, c, h⟩ := random_cover (hj y hy' hl.upper) hshape hbox
    (hn hs' y hy) hD ht (gapPrimes (R ^ 100) (H * R ^ 100))
  obtain ⟨-, hl₁, hl₂⟩ := hl.large.endpoints hr
  exact complete_cover hl₁ (hl₂.trans (Nat.le_self_pow (by decide) _))
    (by omega) (by omega) hl.prod a c ((add_le_add le_rfl h).trans hu)

end MathlibExt.NumberTheory.GapCover
