/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Discrepancy
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.PrimePowers
import Mathlib.Tactic

/-!
# Strict excess of the translated prime sums

Normalize the ordinary sum by `N log(R)^6` and the translated sums by the same
factor times `log(2N)`. The additional density in the prime main term cancels the
ratio of the fixed modulus to its totient.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology WantedExt.NumberTheory.Polymath8b
open ArithmeticFunction (vonMangoldt)

noncomputable section

variable {W v N : ℕ}

private def upperSum (W N : ℕ) :=
  (N + 151 : ℝ) / W * box W (radius N) 6 (fun d => profile W (radius N) d ^ 2) +
    totalError (radius N) (fun _ => 2)

private def lowerSum (W v N : ℕ) (i : Fin 6) :=
  lambdaSum N / W.totient * lower W (radius N) - totalError (radius N) (primeError W N) -
    ∑ n ∈ Icc N (2 * N) with ¬n.Prime,
      vonMangoldt n * weight W v (radius N) (univ.erase i) (shift i) n

private theorem upper_asymptotic (hw : 0 < W) :
    Tendsto (fun N : ℕ => upperSum W N / (N * log (radius N) ^ 6)) atTop
      (𝓝 (density W ^ 6 / W * (67 / 5040))) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp radius_atTop
  have hc := (hn.const_div_atTop 151).add_const 1
  have hu := (upper_limit hw).comp radius_atTop
  have he := counting_limit.div_atTop ((tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0)).comp hl)
  have ht := ((hc.div_const (W : ℝ)).mul hu).add he
  rw [zero_add, add_zero, show 1 / (W : ℝ) * (density W ^ 6 * (67 / 5040)) =
    density W ^ 6 / W * (67 / 5040) by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [upperSum, Function.comp_apply]
  rw [div_add_one (by positivity : (N : ℝ) ≠ 0)]
  ring

private theorem lower_asymptotic (H : Presieve W v) (h : ElliottHalberstam) (i : Fin 6) :
    Tendsto (fun N : ℕ => lowerSum W v N i / (N * log (radius N) ^ 6 * log (2 * N))) atTop
      (𝓝 (density W ^ 6 / W * (49 / 100) * (23 / 5040 - 169 * 112 / 10 ^ 10))) := by
  have hw := H.pos
  have ht := Nat.totient_pos.mpr hw
  have hl := tendsto_log_atTop.comp radius_atTop
  have hl' := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))
  have he := ((discrepancy_limit h hw).add (nonprime_limit H i)).div_atTop
    (((tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0)).comp hl).atTop_mul_atTop₀ hl')
  have hs := ((((lambda_limit.div_const (W.totient : ℝ)).mul
    ((lower_limit hw).comp radius_atTop)).mul radius_ratio).sub he)
  rw [sub_zero, show 1 / (W.totient : ℝ) * (density W ^ 7 * (23 / 5040 - 169 * 112 / 10 ^ 10)) *
    (49 / 100) = density W ^ 6 / W * (49 / 100) * (23 / 5040 - 169 * 112 / 10 ^ 10) by
      unfold density
      field_simp] at hs
  apply hs.congr'
  filter_upwards [log_bounds] with N hN
  have hl0 := log_pos hN.1
  simp only [lowerSum, Function.comp_apply]
  rw [show log (radius N) ^ 7 = log (radius N) ^ 6 * log (radius N) from pow_succ _ 6]
  field_simp
  ring

private theorem margin (hw : 0 < W) :
    density W ^ 6 / W * (67 / 5040) <
      6 * (density W ^ 6 / W * (49 / 100) * (23 / 5040 - 169 * 112 / 10 ^ 10)) := by
  have ht := Nat.totient_pos.mpr hw
  have hpos : 0 < density W ^ 6 / W := by unfold density; positivity
  have he : 6 * ((49 : ℝ) / 100) * (23 / 5040 - 169 * 112 / 10 ^ 10) - 67 / 5040 =
      231231737 / 1968750000000 := by norm_num
  have hm : (1 : ℝ) / 10000 < 6 * (49 / 100) * (23 / 5040 - 169 * 112 / 10 ^ 10) -
      67 / 5040 := by rw [he]; norm_num
  have hh := sub_pos.mp ((by norm_num : (0 : ℝ) < 1 / 10000).trans hm)
  exact (mul_lt_mul_of_pos_left hh hpos).trans_eq (by ring)

private theorem excess (H : Presieve W v) (h : ElliottHalberstam) (i : Fin 6) :
    ∀ᶠ N : ℕ in atTop, log (2 * N) * upperSum W N < 6 * lowerSum W v N i := by
  have he := (upper_asymptotic H.pos).eventually_lt
    ((lower_asymptotic H h i).const_mul 6) (margin H.pos)
  filter_upwards [he, log_bounds, eventually_gt_atTop 1] with N hn hl hN
  have hx := log_pos hl.1
  have hn' : (1 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 < log (2 * N) := log_pos (by linarith)
  rw [← mul_div_assoc, ← div_div _ _ (log (2 * N)), lt_div_iff₀ h0, div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right (by positivity : 0 < (N : ℝ) * log (radius N) ^ 6)] at hn
  rwa [mul_comm]

private theorem lowerSum_le (H : Presieve W v) (i : Fin 6) :
    ∀ᶠ N : ℕ in atTop, lowerSum W v N i ≤
      ∑ n ∈ Icc N (2 * N) with n.Prime,
        vonMangoldt n * weight W v (radius N) (univ.erase i) (shift i) n := by
  filter_upwards [log_bounds, fits W, eventually_gt_atTop 0] with N hl hf hn
  rw [lowerSum, sub_le_iff_le_add, sum_filter_add_sum_filter_not]
  exact prime_sum H hn hl.1 i (hf.1.trans_lt hf.2)

/-- Under dyadic Elliott–Halberstam, for a fixed presieve and all sufficiently large `N`,
the sum of the six translated prime sums with their von Mangoldt weights exceeds `log(2N)`
times the sum of the ordinary weights over `[N-150,2N]`. -/
public theorem positive (H : Presieve W v) (h : ElliottHalberstam) :
    ∀ᶠ N : ℕ in atTop,
      log (2 * N) * (∑ n ∈ Icc (N - 150) (2 * N), weight W v (radius N) univ 0 n) <
        ∑ i : Fin 6, ∑ n ∈ Icc N (2 * N) with n.Prime,
          vonMangoldt n * weight W v (radius N) (univ.erase i) (shift i) n := by
  filter_upwards [eventually_all.mpr (excess H h), eventually_all.mpr (lowerSum_le H),
    eventually_ge_atTop 150, log_bounds] with N he hl hn hx
  have hlog : 0 ≤ log (2 * N) := log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ordinary_sum H hn hx.1) hlog)
  have hc := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 6))) univ_nonempty
    (fun i _ => (he i).trans_le (mul_le_mul_of_nonneg_left (hl i) (by norm_num)))
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat, ← Finset.mul_sum] at hc
  exact lt_of_mul_lt_mul_left hc (by norm_num)

end

end MetaMathlibExt.SmoothPrimePairsEH
