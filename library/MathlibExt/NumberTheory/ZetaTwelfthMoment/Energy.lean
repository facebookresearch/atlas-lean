/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShellExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy at a set of large values

The harmonic diagonal and the sum of the discarded terms contribute at most a fixed
multiple of the logarithm at each center. A larger threshold therefore forces a large
sum of retained terms, to which the folded estimate applies.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real

/-- A common logarithmic majorant for the indices, displacements and frequencies. -/
@[expose] public def logScale (T : ℝ) : ℝ := 1 + log (512 * T)

/-- For `T ≥ 1`, the logarithmic scale `1 + log (512 T)` is at least one. -/
public lemma one_le_logScale {T : ℝ} (hT : 1 ≤ T) : 1 ≤ logScale T :=
  le_add_of_nonneg_right (log_nonneg (by linarith))

/-- For `T ≥ 1`, the logarithmic scale dominates `log (64 T)`. -/
public lemma logScale_upper {T : ℝ} (hT : 1 ≤ T) : log (64 * T) ≤ logScale T := by
  unfold logScale
  linarith [log_le_log (by linarith : 0 < 64 * T) (show 64 * T ≤ 512 * T by linarith)]

private lemma index_log {T : ℝ} (hT : 1 ≤ T) : 1 + log ⌊64 * T⌋₊ ≤ logScale T := by
  have hp := Nat.floor_pos.mpr (show 1 ≤ 64 * T by linarith)
  have hl := Nat.floor_le (by linarith : 0 ≤ 64 * T)
  exact add_le_add_right (log_le_log (by exact_mod_cast hp) (by linarith)) _

private lemma scales_exist {T G : ℝ} (hT : 1 ≤ T) (hg : 4 ≤ G) (hG : G ≤ T) :
    ∃ K : ℕ, 64 * T ≤ scale G K ∧ K ≤ 2 * logScale T ∧
      ∀ j ∈ range K, 1 + log (3 * scale G j) ≤ logScale T := by
  have hg0 : 0 < G := by linarith
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ 128 * T / G by
    rw [le_div_iff₀ hg0]; linarith) (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hg0] at hk
  rw [div_lt_iff₀ hg0] at hk'
  refine ⟨k + 1, by unfold scale; linarith, ?_, ?_⟩
  · have hh : (2 : ℝ) ^ k ≤ 512 * T := by nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
    have hl := log_le_log (by positivity) hh
    rw [log_pow] at hl
    have h₂ : 1 / 2 ≤ log 2 := by
      convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    unfold logScale
    push_cast
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
  · intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk)
      hg0.le
    unfold scale logScale
    exact add_le_add_right (log_le_log (by positivity) (by linarith)) _

private lemma energy_main {K : ℕ} {T G C : ℝ} (hT : 1 ≤ T) (hG : 4 ≤ G)
    (hK : 64 * T ≤ scale G K) (hk : (K : ℝ) ≤ 2 * logScale T) (hC : 0 < C)
    (he : ∀ X t : ℝ, 2 ≤ X → G / X ∈ Set.Icc (0 : ℝ) 2 → t ∈ Set.Icc (T / 2) (3 * T) →
      ‖shellSum window T X G t - retained window ⌊10 * T / X ^ 2⌋₊ X G t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (T / 2) (3 * T)) :
    energy T G t ≤ (‖window 0‖ + 4 * C) * logScale T + 2 * (mainSum window T G K t).re := by
  have ht0 := zero_lt_one.trans_le hT
  have hg0 : 0 < G := by linarith
  have h := energy_le_pairs ht0 G t
  rw [pairs_eq_shells ht0 (by linarith) hK] at h
  let g (j : ℕ) := shellSum window T (scale G j) G t
  have he' : (∑ j ∈ range K, g j).re - (mainSum window T G K t).re ≤ 2 * logScale T * C := by
    rw [← Complex.sub_re, mainSum, ← sum_sub_distrib]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ C ?_).trans ?_
    · intro j _
      have hj : 2 ≤ scale G j := by linarith [scale_ge hg0 j]
      have hp : 0 < scale G j := by linarith
      exact he _ t hj ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith [scale_ge hg0 j])⟩ ht
    · rw [nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right hk hC.le
  unfold g at he'
  linarith only [h, he', mul_le_mul_of_nonneg_left (index_log hT) (norm_nonneg (window 0))]

/-- **Energy inequality for large centers.** There exist constants `A > 0` and `C > 0` with
the following property. Let `T ≥ 1`, `4 ≤ G ≤ T`, `D ≥ 0`, `L = 1 + log (512 T)` and
`S ⊆ {0,…,⌊64 T⌋}`. If the heights `y + iG` for `i ∈ S` lie in `[T/2,3T]` with diameter
at most `D` and each packet energy there exceeds `A L`, then
`(#S · L)² ≤ C (T/G²) L³ #S (L/G + #S (GL + √(GD))/T)`. -/
public theorem large_energy :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (T G D y : ℝ) (S : Finset ℕ),
      1 ≤ T → 4 ≤ G → G ≤ T → 0 ≤ D → (∀ i ∈ S, i ≤ ⌊64 * T⌋₊) →
      (∀ i ∈ S, height y G i ∈ Set.Icc (T / 2) (3 * T)) →
      (∀ i ∈ S, ∀ j ∈ S, |height y G j - height y G i| ≤ D) →
      (∀ i ∈ S, A * logScale T < energy T G (height y G i)) →
      let L := logScale T
      (S.card * L) ^ 2 ≤ C * (T / G ^ 2) * L ^ 3 * S.card *
        (L / G + S.card * ((G * L + √(G * D)) / T)) := by
  obtain ⟨B, hB, h⟩ := shellSum_error window
  obtain ⟨C, hC, hm⟩ := mainSum_energy window
  refine ⟨‖window 0‖ + 4 * B + 2, C, by positivity, hC, ?_⟩
  intro T G D y S hT hG hg hD hi ht hd hlarge L
  obtain ⟨K, hK, hk, hlog⟩ := scales_exist hT hG hg
  have hl : 0 < L := zero_lt_one.trans_le (one_le_logScale hT)
  have hl' : 1 + log (10 * T) ≤ L := by
    unfold L logScale
    exact add_le_add_right (log_le_log (by linarith) (by linarith)) _
  have hmain := hm T G D L y ⌊64 * T⌋₊ K S hT (by linarith) hD (index_log hT) hl' hlog hi
    (fun i h ↦ (ht i h).1) hd
  refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans hmain
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  have he := energy_main hT hG hK hk hB (fun X t ↦ h T X G t (zero_lt_one.trans_le hT)) (ht i hi)
  unfold L
  linarith only [he, hlarge i hi]

end MetaMathlibExt.ZetaTwelfthMoment
