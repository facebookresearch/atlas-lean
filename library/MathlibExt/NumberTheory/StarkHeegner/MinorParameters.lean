/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.MinorComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An integer rectangle for the fixed logarithms

The two row dimensions are proportional to the integer part of the logarithmic height. Summing
the two row indices exactly avoids replacing every row by its largest polynomial degree.
-/

namespace MetaMathlibExt.StarkHeegner

open Finset Real

private lemma triangle {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, (i : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
  have h : (∑ i ∈ range n, (i : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using
      congrArg (fun j : ℕ ↦ (j : ℝ)) (sum_range_id_mul_two n)
  rw [Nat.cast_sub hn, Nat.cast_one] at h
  linarith only [h]

private lemma scalar_contradiction {b n k l R S w : ℝ} (hb : 20 ≤ b) (hn : n = 7200000 * b ^ 2)
    (hk : k = 450000 * b) (hl : l = 16 * b) (hR : R = 3616 * b) (hS : S = 2000 * b)
    (hw : w ≤ 2.5 * b) (hnlog : log (n + 1) ≤ 24 + 2 * b) :
    ¬(n * (n - 1) / 2 * log 4 ≤ log 24 + 5 * n * log (n + 1) + n * log 2 +
      n * (k - 1) / 2 * (log 4 + 4 * w) + n * (l - 1) / 2 * (14 * R + 33 * S)) := by
  intro h
  have hb0 : 0 ≤ b := by linarith only [hb]
  have hnb : 1 ≤ n := by nlinarith only [hn, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hb 2]
  have hnp : 0 < n := zero_lt_one.trans_le hnb
  have hlog24 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)
  have hnorm : (n - 1) / 2 * log 4 ≤ 24 + 5 * log (n + 1) + log 2 +
      (k - 1) / 2 * (log 4 + 4 * w) + (l - 1) / 2 * (14 * R + 33 * S) := by
    apply le_of_mul_le_mul_left (a := n) _ hnp
    linarith only [h, hnb, hlog24]
  have hlog4 : (1 : ℝ) ≤ log 4 := (le_log_iff_exp_le (by norm_num)).mpr
    (exp_one_lt_three.le.trans (by norm_num))
  have hlog4' : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have hleft := mul_le_mul_of_nonneg_left hlog4 (by linarith only [hnb] : 0 ≤ (n - 1) / 2)
  have hcoef : log 4 + 4 * w ≤ 2 + 10 * b := by linarith only [hlog4', hw]
  have hterm := mul_le_mul_of_nonneg_left hcoef (by linarith only [hk, hb] : 0 ≤ (k - 1) / 2)
  rw [hk, hl, hR, hS, hn] at hnorm
  rw [hn] at hleft
  rw [hk] at hterm
  rw [hn] at hnlog
  nlinarith only [hnorm, hleft, hterm, hnlog, log_two_lt_d9, hb, mul_nonneg hb0 (sub_nonneg.mpr hb)]

/-- **Contradiction for the fixed determinant parameters.** For $b\ge20$ integral, set
$K=450000b$, $L=16b$, $R=3616b$, $S=2000b$, $N=KL$. If $\log W\le5b/2$, these data violate
the logarithmic size comparison for the full row set $(\ell,k)$, $\ell<L$, $k<K$.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds*
(§3, (7.4)–(7.8))][openmaths2026twologsii]. The rectangle and constants are chosen here. -/
public theorem rectangle_contradiction (b W : ℕ) (hb : 20 ≤ b) (hw : log W ≤ 2.5 * b) :
    let K := 450000 * b
    let L := 16 * b
    let N := Fintype.card (Fin L × Fin K)
    ¬((∑ i ∈ range N, (i : ℝ)) * log 4 ≤ log 24 + 5 * N * log (N + 1) + N * log 2 +
      (∑ i : Fin L × Fin K, (i.2.val : ℝ)) * (log 4 + 4 * log W) +
      (∑ i : Fin L × Fin K, (i.1.val : ℝ)) * (14 * (3616 * (b : ℝ)) + 33 * (2000 * b))) := by
  intro K L N h
  have hkp : 0 < K := by dsimp only [K]; omega
  have hlp : 0 < L := by dsimp only [L]; omega
  have hN : N = L * K := by simp [N]
  have hn : 0 < N := hN ▸ Nat.mul_pos hlp hkp
  have hnr : (N : ℝ) = L * (K : ℝ) := by exact_mod_cast hN
  have hk : (K : ℝ) = 450000 * b := by dsimp [K]; push_cast; rfl
  have hl : (L : ℝ) = 16 * b := by dsimp [L]; push_cast; rfl
  have he : (N : ℝ) = 7200000 * (b : ℝ) ^ 2 := by rw [hnr, hk, hl]; ring
  have htri (n : ℕ) (hn' : 0 < n) : (∑ i : Fin n, (i.val : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ)), triangle hn']
  have hsk : (∑ i : Fin L × Fin K, (i.2.val : ℝ)) = N * ((K : ℝ) - 1) / 2 := by
    rw [Fintype.sum_prod_type]; simp [htri K hkp, hnr, nsmul_eq_mul]; ring
  have hsl : (∑ i : Fin L × Fin K, (i.1.val : ℝ)) = N * ((L : ℝ) - 1) / 2 := by
    rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul, ← mul_sum, htri L hlp, hnr]; ring
  have hb' : (20 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : 0 < (b : ℝ) := by linarith only [hb']
  have hlogN : log ((N : ℝ) + 1) ≤ 24 + 2 * b := by
    have hle : (N : ℝ) + 1 ≤ 2 ^ 24 * (b : ℝ) ^ 2 := by
      nlinarith only [he, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) hb' 2]
    have hh := log_le_log (by positivity) hle
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh, log_two_lt_d9, log_le_sub_one_of_pos hbp]
  rw [hsk, hsl, triangle hn] at h
  exact scalar_contradiction hb' he hk hl rfl rfl hw hlogN h

end MetaMathlibExt.StarkHeegner
