/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.PrimeRanges
public import MathlibExt.NumberTheory.GapCover.ShiftTuples
public import MathlibExt.NumberTheory.GapCover.WeightedBox
import Mathlib.Tactic

/-!
# Prime samples for the weighted construction

Use steps in `(R¹⁰⁰,100 R¹⁰⁰]`. Place the lower cutoff for targets at the upper
step endpoint times `k` times the primorial, so the shifts leave positive
starts. For fixed positive gain and exceptional fraction, the chosen samples
work for all large `R` when the target interval ends at least a hundred times
above its lower cutoff and at most at `R²⁰⁰`.
-/

open Real Filter

namespace MathlibExt.NumberTheory.GapCover

/-- The multiplier for the lower cutoff of the target sample. -/
@[expose] public def targetFactor (k w : ℕ) := 100 * (k * primorial w)

private lemma sample_shape {R k w y : ℕ} (hk : 0 < k) (hr : k * primorial w ≤ R)
    (hy : targetFactor k w * R ^ 100 ≤ y) :
    BoxShape (gapPrimes (R ^ 100) (100 * R ^ 100))
      (gapPrimes (targetFactor k w * R ^ 100) y) w k y := by
  have h (p : ℕ) (hp : p ≤ 100 * R ^ 100) :
      k * primorial w * p ≤ targetFactor k w * R ^ 100 := by
    refine (Nat.mul_le_mul_left (k * primorial w) hp).trans_eq ?_
    unfold targetFactor
    ring
  refine ⟨hk, ?_, fun q hq => (mem_gapPrimes.mp hq).2.2, ?_⟩
  · intro p hp
    obtain ⟨hp, hl, hu⟩ := mem_gapPrimes.mp hp
    exact ⟨hp, hr.trans_lt ((Nat.le_self_pow (by decide) _).trans_lt hl), (h p hu).trans hy⟩
  · intro q hq p hp
    exact (h p (mem_gapPrimes.mp hp).2.2).trans_lt (mem_gapPrimes.mp hq).2.1

/-- For `G > 0` and `δ > 0` there exist fixed positive integers `k,w` such that for every
sufficiently large `R` and `100 H R¹⁰⁰ ≤ y ≤ R²⁰⁰`, where `H = targetFactor k w`, the prime
sets `P` in `(R¹⁰⁰,100 R¹⁰⁰]` and `Q` in `(H R¹⁰⁰,y]` satisfy `BoxShape P Q w k y`. There
exist weights satisfying `WeightedBox` for `offsets w k` with entry bound `R⁶/y`, score
threshold `G log R |P| / (64 y)` and exceptional fraction `δ`. -/
public theorem cover_samples {G δ : ℝ} (hG : 0 < G) (hδ : 0 < δ) :
    ∃ k w : ℕ, 0 < k ∧ 0 < w ∧ ∀ᶠ R : ℕ in atTop, ∀ y : ℕ,
      100 * (targetFactor k w * R ^ 100) ≤ y → y ≤ R ^ 200 →
      let P := gapPrimes (R ^ 100) (100 * R ^ 100)
      let Q := gapPrimes (targetFactor k w * R ^ 100) y
      BoxShape P Q w k y ∧
        ∃ b, WeightedBox P Q (offsets w k) y ((R : ℝ) ^ 6 / y)
          (G * log R * P.card / (64 * y)) δ b := by
  obtain ⟨k, w, hk, hw, hb⟩ := weighted_box hG hδ (by norm_num : (0 : ℝ) < 100)
  refine ⟨k, w, hk, hw, ?_⟩
  filter_upwards [hb, eventually_rangeCounts, eventually_ge_atTop (k * primorial w),
    eventually_ge_atTop w] with R h hc hr hw' y hy hy'
  have hR := hc.pos
  have hf : 100 ≤ targetFactor k w := Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (primorial_pos w))
  have h₁ := Nat.mul_le_mul_right (R ^ 100) hf
  have h₂ : R ^ 100 ≤ 100 * R ^ 100 := by omega
  have h₃ : targetFactor k w * R ^ 100 ≤ y := by omega
  have h₄ := h₂.trans h₁
  have hs := sample_shape hk hr h₃
  have ha : R ^ 11 ≤ R ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb' : R ^ 2 ≤ R ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨hs, h _ _ _ _ (ha.trans h₂) (ha.trans (h₄.trans h₃)) ?_ ?_
    (hc.dense le_rfl le_rfl (h₁.trans (h₃.trans hy'))) (hc.dense h₄ hy hy') ?_⟩
  · intro p hp
    obtain ⟨h₅, h₆, h₇⟩ := mem_gapPrimes.mp hp
    exact ⟨h₅, hb'.trans_lt h₆, h₇⟩
  · intro q hq
    obtain ⟨h₅, h₆, h₇⟩ := mem_gapPrimes.mp hq
    exact ⟨h₅, hb'.trans_lt (h₄.trans_lt h₆),
      hw'.trans_lt ((Nat.le_self_pow (by decide) _).trans_lt (h₄.trans_lt h₆)), h₇⟩
  · intro q hq p hp j
    exact (Nat.le_add_left _ _).trans_eq (hs.start hp hq j).2

end MathlibExt.NumberTheory.GapCover
