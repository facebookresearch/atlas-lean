/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.LargeReduction
import MathlibExt.NumberTheory.RobinCriterion.PrimeCertificate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Robin's inequality under RH for logarithms from 450 to 500000

Assume RH and let `n` be a positive integer with `450 ≤ log n ≤ 500000`. Split the range of
`√(2 log n)` into seven closed intervals. For a band `[a,b]`, primes above `b` with `4p ≤ a²`
are eligible throughout. Integer lower bounds on the square root and a power of two give a
single comparison per band.
-/

namespace MetaMathlibExt.Robin

private theorem band (a b k m w : ℕ) (ps : List ℕ)
    (hc : 0 < k ∧ 0 < m ∧ 2 * 2 ^ k ≤ a ^ 2 ∧ 2 * m ^ 2 ≤ a ^ 2)
    (hw : w ≤ lowerSum a b ps)
    (hgap : (0.1 + 2.1 / (m : ℝ)) * (1 + 1 / (0.69 * k)) <
      (w : ℝ) / 1000000000 * m * (0.69 * k))
    (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : (a : ℝ) ≤ Real.sqrt (2 * Real.log n))
    (hb : Real.sqrt (2 * Real.log n) ≤ b) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  let x := Real.log n
  have hx0 : 0 < x := by unfold x; linarith
  have he := (Real.le_sqrt (by positivity : 0 ≤ (a : ℝ)) (by positivity : 0 ≤ 2 * x)).mp ha
  obtain ⟨hk, hm, h₂, h₃⟩ := hc
  have hpow : 2 * (2 : ℝ) ^ k ≤ (a : ℝ) ^ 2 := by exact_mod_cast h₂
  have hsq : 2 * (m : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by exact_mod_cast h₃
  have hm' := (Real.le_sqrt (by positivity : 0 ≤ (m : ℝ)) hx0.le).mpr (by linarith)
  have hl : 0.69 * (k : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) (by linarith : (2 : ℝ) ^ k ≤ x)
    rw [Real.log_pow] at h
    nlinarith [Real.log_two_gt_d9, Nat.cast_pos (α := ℝ) |>.mpr hk]
  obtain ⟨s, hs, hz⟩ := lowerSum_bound a b ps
  refine robin_of_prime_sum rh hn (rfl : Real.log n = x) hx s ?_ ?_
  · intro p hp
    obtain ⟨h, hl, hu⟩ := hs p hp
    have hu' : 4 * (p : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hu
    exact ⟨h, hb.trans_lt (Nat.cast_lt.mpr hl), by linarith⟩
  · have hw' : (w : ℝ) / 1000000000 ≤ 0.48 * (∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000), mul_comm]
      exact (Nat.cast_le.mpr hw).trans hz
    have hlog : 0 < Real.log x := lt_of_lt_of_le (by positivity) hl
    refine lt_of_le_of_lt (mul_le_mul (add_le_add_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm') _)
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl) _)
      (by positivity) (by positivity)) (hgap.trans_le ?_)
    exact mul_le_mul (mul_le_mul hw' hm' (by positivity) (by positivity)) hl
      (by positivity) (by positivity)

private theorem band30 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 30 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 40) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 30 40 8 21 2046138
    [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band40 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 40 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 58) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 40 58 9 28 1180338
    [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band58 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 58 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 95) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 58 95 10 41 612737
    [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
      191, 193, 197, 199, 211, 223, 227, 229, 233]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band95 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 95 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 148) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 95 148 12 67 265647
    [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
      241, 251]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band148 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 148 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 268) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 148 268 13 104 143445
    [269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
      379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
      487, 491, 499, 503]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band268 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 268 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 539) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 268 539 15 189 62403
    [541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
      647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
      769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
      887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

private theorem band539 (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n)
    (ha : 539 ≤ Real.sqrt (2 * Real.log n)) (hb : Real.sqrt (2 * Real.log n) ≤ 1000) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  refine band 539 1000 17 381 25623
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
      1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
      1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
      1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
      1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
      1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609]
    (by decide) (by decide +kernel) (by norm_num) rh hn hx (by simpa using ha) (by simpa using hb)

/-- Under RH the strict Robin inequality holds for positive `n` with
`450 ≤ log n ≤ 500000`, including both endpoints. -/
public theorem robin_of_intermediate_log (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n)
    (hx : 450 ≤ Real.log n) (hu : Real.log n ≤ 500000) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have h : 30 ≤ Real.sqrt (2 * Real.log n) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rcases le_total (Real.sqrt (2 * Real.log n)) 40 with hb | hb
  · exact band30 rh hn hx h hb
  have h40 := hb
  rcases le_total (Real.sqrt (2 * Real.log n)) 58 with hb | hb
  · exact band40 rh hn hx h40 hb
  have h58 := hb
  rcases le_total (Real.sqrt (2 * Real.log n)) 95 with hb | hb
  · exact band58 rh hn hx h58 hb
  have h95 := hb
  rcases le_total (Real.sqrt (2 * Real.log n)) 148 with hb | hb
  · exact band95 rh hn hx h95 hb
  have h148 := hb
  rcases le_total (Real.sqrt (2 * Real.log n)) 268 with hb | hb
  · exact band148 rh hn hx h148 hb
  have h268 := hb
  rcases le_total (Real.sqrt (2 * Real.log n)) 539 with hb | hb
  · exact band268 rh hn hx h268 hb
  have h539 := hb
  exact band539 rh hn hx h539 (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)

end MetaMathlibExt.Robin
