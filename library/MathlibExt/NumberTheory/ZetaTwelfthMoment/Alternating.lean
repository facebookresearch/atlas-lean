/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry2Faulhaber

/-!
# Ordered alternating sums in the first quadrant

Starting the sum at one with sign `(-1)^n` negates the usual eta partial sums.
-/

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Complex Filter MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry2Faulhaber
open scoped Topology

/-- **Alternating Dirichlet series in the first quadrant.** For `0 < re s` and `0 < im s`,
the ordered partial sums of `(-1)^n / n^s` from `1` to `N` converge to
`(2^(1-s) - 1) ζ(s)`. This follows from the first part of
`ramanujan_part1_ch7_entry2_faulhaber` by changing the sign and index. -/
public theorem tendsto_alternating {s : ℂ} (hr : 0 < s.re) (hi : 0 < s.im) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (-1 : ℂ) ^ n / (n : ℂ) ^ s) atTop
      (𝓝 (((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s)) := by
  have hs : s ≠ 1 := by rintro rfl; simp at hi
  have h := (ramanujan_part1_ch7_entry2_faulhaber.1 s hr).neg
  rw [chapter7Eta, ite_eq_right hs, ← neg_mul, neg_sub] at h
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [chapter7EtaPartialSum, ← sum_neg_distrib]
  rw [← Ico_add_one_right_eq_Icc,
    ← sum_Ico_add' (fun n : ℕ ↦ (-1 : ℂ) ^ n / (n : ℂ) ^ s) 0 N 1, ← range_eq_Ico]
  simp only [chapter7EtaTerm, chapter7NatCpow, pow_succ, mul_neg_one, neg_div]
  rfl

end MetaMathlibExt.ZetaTwelfthMoment
