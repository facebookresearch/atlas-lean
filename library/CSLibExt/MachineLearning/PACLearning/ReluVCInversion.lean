/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import CSLibExt.MachineLearning.PACLearning.TraceCard
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities

/-!
# VC inversion of the BHLM shatter bound

The numeric last step of the piecewise-linear (ReLU) network VC
bound of Bartlett, Harvey, Liaw and Mehrabian, as presented in
Telgarsky's deep learning theory notes (Theorem 17.4): if a
Boolean class has growth function at most `(12 n L) ^ (p L)`
(with `pL² ≥ 72` and `p ≥ 2`), then its VC dimension is at most
`6 pL ln (pL)`. The hypothesis `2 ≤ p` is needed: at `(p, L) =
(1, 9)` the bare inversion fails.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- Inversion of the BHLM shatter bound: if
`2 ^ n ≤ (12 n L) ^ (p L)` with `2 ≤ p` and `72 ≤ p L²`, then
`n ≤ 6 pL log (pL)`. -/
theorem le_six_mul_log_of_two_pow_le_bhlm (p L n : ℕ) (hp : 2 ≤ p)
    (hpL : 72 ≤ p * L ^ 2)
    (h : (2 : ℝ) ^ n ≤ (12 * (n : ℝ) * (L : ℝ)) ^ (p * L)) :
    (n : ℝ) ≤ 6 * ((p * L : ℕ) : ℝ) * Real.log ((p * L : ℕ) : ℝ) := by
  have hL : L ≠ 0 := by rintro rfl; simp at hpL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpL' : (72 : ℝ) ≤ p * L ^ 2 := by exact_mod_cast hpL
  have hL0 : (0 : ℝ) < L := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 : 4 ≤ 6 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hll : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hsum : Real.log 72 ≤ Real.log p + 2 * Real.log L := by
    have := Real.log_le_log (by norm_num) hpL'
    rwa [Real.log_mul hp0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at this
  push_cast
  have hA : (1 : ℝ) ≤ p * L := by nlinarith only [hp2, hL1]
  have hlogA : Real.log (p * L) = Real.log p + Real.log L := Real.log_mul hp0.ne' hL0.ne'
  have hlogA0 : 0 < Real.log (p * L) := by linarith only [hlogA, hlp, hll, h2]
  have hcoef := mul_le_mul_of_nonneg_right h2 hlogA0.le
  by_contra! hcon
  have hx : 0 < 6 * (p * L : ℝ) * Real.log (p * L) := by positivity
  have hn : (0 : ℝ) < n := hx.trans hcon
  -- The threshold lies where `x ↦ x log 2 - p L log x` is strictly increasing.
  have hdiv : (p * L : ℝ) / Real.log 2 ≤ 6 * (p * L : ℝ) * Real.log (p * L) := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hslope : 1 ≤ 6 * Real.log (p * L) * Real.log 2 := by
      linarith only [hcoef, hlogA, hlp, hll, h2]
    linarith only [mul_le_mul_of_nonneg_left hslope (zero_le_one.trans hA)]
  have hmono := Real.mul_sub_mul_log_lt_mul_sub_mul_log (p * L) (Real.log 2) _ n hA
    (Real.log_pos one_lt_two) hdiv hcon hx
  have hle := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hL0.ne',
    Real.log_mul (by norm_num) hn.ne', Nat.cast_mul] at hle
  -- Bound `log (log (p L))` by the tangent to `log` at 2.
  have hbase : Real.log 12 + Real.log L + Real.log (6 * (p * L : ℝ) * Real.log (p * L)) ≤
      6 * Real.log (p * L) * Real.log 2 := by
    have hlogx : Real.log 12 + Real.log (6 * (p * L : ℝ) * Real.log (p * L)) =
        Real.log 72 + Real.log (p * L) + Real.log (Real.log (p * L)) := by
      rw [← Real.log_mul (by norm_num) hx.ne', ← Real.log_mul (by norm_num) (by positivity),
        ← Real.log_mul (by positivity) hlogA0.ne']
      ring_nf
    have htan := Real.log_le_sub_one_of_pos (half_pos hlogA0)
    rw [Real.log_div hlogA0.ne' two_ne_zero] at htan
    linarith only [hlogx, htan, hcoef, hlogA, hsum, hlp, h72, Real.log_three_lt_d9]
  linarith only [hmono, hle, mul_le_mul_of_nonneg_left hbase (zero_le_one.trans hA)]

/-- VC corollary for any Boolean class with a BHLM-shaped growth
bound. The growth hypothesis starts at `n = 1`: at `n = 0` the
right side is `0` while `growthFunction C 0 = 1` for a nonempty
class. -/
theorem vcDim_le_of_growthFunction_le_bhlm {α : Type*}
    (C : ConceptClass α Bool) (p L : ℕ) (hp : 2 ≤ p)
    (hpL : 72 ≤ p * L ^ 2)
    (hgrowth : ∀ n, 1 ≤ n →
      (growthFunction C n : ℝ) ≤ (12 * (n : ℝ) * (L : ℝ)) ^ (p * L)) :
    HasFiniteVCDim C ∧
      (vcDim C : ℝ) ≤ 6 * ((p * L : ℕ) : ℝ) * Real.log ((p * L : ℕ) : ℝ) := by
  have hB : 0 ≤ 6 * ((p * L : ℕ) : ℝ) * Real.log ((p * L : ℕ) : ℝ) := by positivity
  have hkey (W : Finset α) (hW : SetShatters C ↑W) :
      W.card ≤ ⌊6 * ((p * L : ℕ) : ℝ) * Real.log ((p * L : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor
    rcases W.card.eq_zero_or_pos with h0 | h0
    · rwa [h0, Nat.cast_zero]
    · have h := traceFamily_card_le_growthFunction C W
      rw [setShatters_iff_card_traceFamily.1 hW] at h
      exact le_six_mul_log_of_two_pow_le_bhlm p L W.card hp hpL
        ((by exact_mod_cast h : (2 : ℝ) ^ W.card ≤ growthFunction C W.card).trans (hgrowth _ h0))
  exact ⟨hasFiniteVCDim_iff.2 ⟨_, hkey⟩,
    (Nat.le_floor_iff hB).1 (csSup_le' fun _ ⟨W, hcard, hW⟩ => hcard ▸ hkey W hW)⟩

end Cslib.MachineLearning.PACLearning
