/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.Combinatorics.ReducedComplexities
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.NumberTheory.TothOddZeta

/-!
# A paperfolding Dirichlet series at odd integers

We evaluate the Dirichlet series with regular-paperfolding coefficients at each odd integer
greater than one in terms of an even-index Euler number and a power of π.

Source: László Tóth, *Evaluating ζ(s) at Odd Positive Integers Using Automatic Dirichlet
Series*, Journal of Integer Sequences 28 (2025), Article 25.4.4, Lemma 5 (`jis-2025-25.4.4-lem-5`);
`bₙ` read from arXiv:2508.04151v1.
-/

namespace MetaMathlibExt

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry
open MathlibExt.Combinatorics.ReducedComplexitiesWanted
  (paperfoldingSeq paperfoldingSeq_even paperfoldingSeq_odd)

open hurwitzZeta_three_quarters_two_mul_add_one (term progression odd_difference)

namespace tsum_paperfolding_two_mul_add_one

private noncomputable def pfterm (s n : ℕ) : ℝ :=
  (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ s

private lemma summable_pfterm {s : ℕ} (hs : 1 < s) : Summable (pfterm s) := by
  have hbase : Summable (fun n : ℕ => term s (n + 1)) :=
    (Real.summable_one_div_nat_pow.mpr hs).comp_injective
      (i := fun n : ℕ => n + 1) (by intro a b h; dsimp at h; omega)
  apply Summable.of_norm_bounded hbase
  intro n
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ s := by positivity
  have habs : |2 * ((paperfoldingSeq n).toNat : ℝ) - 1| = 1 := by
    cases paperfoldingSeq n <;> norm_num [Bool.toNat_false, Bool.toNat_true]
  simp only [pfterm, term, Real.norm_eq_abs, abs_div]
  rw [habs, abs_of_pos hpos]

private lemma pfterm_odd (s j : ℕ) :
    pfterm s (2 * j + 1) = (1 / (2 : ℝ) ^ s) * pfterm s j := by
  have h2 : ((2 * j + 1 + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [pfterm, paperfoldingSeq_odd, h2, mul_pow]
  have h1 : ((j + 1 : ℕ) : ℝ) ^ s ≠ 0 := by positivity
  have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
  field_simp

private lemma pfterm_even_of_even (s t : ℕ) :
    pfterm s (2 * (2 * t)) = -term s (4 * t + 1) := by
  have hf : paperfoldingSeq (2 * (2 * t)) = false := by
    rw [paperfoldingSeq_even]
    simp
  have h41 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
  simp only [pfterm, term, hf, Bool.toNat_false, Nat.cast_zero, mul_zero, zero_sub, h41,
    neg_div]

private lemma pfterm_even_of_odd (s t : ℕ) :
    pfterm s (2 * (2 * t + 1)) = term s (4 * t + 3) := by
  have hf : paperfoldingSeq (2 * (2 * t + 1)) = true := by
    rw [paperfoldingSeq_even]
    simp [(by omega : (2 * t + 1) % 2 = 1)]
  have h43 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
  simp only [pfterm, term, hf, Bool.toNat_true, Nat.cast_one, mul_one, h43]
  norm_num

private lemma pfterm_split (s : ℕ) (hs : 1 < s) :
    ∑' n, pfterm s n =
      (progression s 3 - progression s 1) + (1 / (2 : ℝ) ^ s) * ∑' n, pfterm s n := by
  have hS : Summable (pfterm s) := summable_pfterm hs
  have hSeven : Summable (fun j => pfterm s (2 * j)) :=
    hS.comp_injective (i := fun j : ℕ => 2 * j) (by intro a b h; dsimp at h; omega)
  have hSodd : Summable (fun j => pfterm s (2 * j + 1)) :=
    hS.comp_injective (i := fun j : ℕ => 2 * j + 1) (by intro a b h; dsimp at h; omega)
  have hsplit := tsum_even_add_odd hSeven hSodd
  have hodd : (∑' j, pfterm s (2 * j + 1)) = (1 / (2 : ℝ) ^ s) * ∑' n, pfterm s n := by
    calc (∑' j, pfterm s (2 * j + 1)) = ∑' j, (1 / (2 : ℝ) ^ s) * pfterm s j :=
            tsum_congr fun j => pfterm_odd s j
      _ = (1 / (2 : ℝ) ^ s) * ∑' n, pfterm s n := tsum_mul_left
  have heven : (∑' j, pfterm s (2 * j)) = progression s 3 - progression s 1 := by
    have h1 : Summable (fun t => pfterm s (2 * (2 * t))) :=
      hSeven.comp_injective (i := fun t : ℕ => 2 * t) (by intro a b h; dsimp at h; omega)
    have h2 : Summable (fun t => pfterm s (2 * (2 * t + 1))) :=
      hSeven.comp_injective (i := fun t : ℕ => 2 * t + 1) (by intro a b h; dsimp at h; omega)
    have hsplit2 := tsum_even_add_odd (f := fun j => pfterm s (2 * j)) h1 h2
    have e1 : (∑' t, pfterm s (2 * (2 * t))) = -progression s 1 := by
      calc (∑' t, pfterm s (2 * (2 * t))) = ∑' t, -term s (4 * t + 1) :=
              tsum_congr fun t => pfterm_even_of_even s t
        _ = -∑' t, term s (4 * t + 1) := tsum_neg
        _ = -progression s 1 := rfl
    have e2 : (∑' t, pfterm s (2 * (2 * t + 1))) = progression s 3 := by
      calc (∑' t, pfterm s (2 * (2 * t + 1))) = ∑' t, term s (4 * t + 3) :=
              tsum_congr fun t => pfterm_even_of_odd s t
        _ = progression s 3 := rfl
    rw [e1, e2] at hsplit2
    linarith [hsplit2]
  rw [heven, hodd] at hsplit
  exact hsplit.symm

end tsum_paperfolding_two_mul_add_one

open tsum_paperfolding_two_mul_add_one

/-- **A paperfolding Dirichlet series at odd integers.** Let $(f_n)_{n \ge 0}$ be the regular
paperfolding sequence, indexed from $0$, and let $E_{2k}$ be the even-index Euler number. For
every integer $k \ge 1$,
$$
(2^{4k+1} - 2^{2k}) \sum_{n \ge 0} \frac{2 f_n - 1}{(n+1)^{2k+1}}
= -\frac{2^{2k-1} \pi^{2k+1} |E_{2k}|}{(2k)!}.
$$

In the source's indexing $b_n = f_{n-1}$ for $n \ge 1$, the sum is
$\sum_{n \ge 1} (2 b_n - 1)/n^{2k+1}$.

Source: László Tóth, *Evaluating ζ(s) at Odd Positive Integers Using Automatic Dirichlet
Series*, Journal of Integer Sequences 28 (2025), Article 25.4.4, Lemma 5 (`jis-2025-25.4.4-lem-5`);
`bₙ` read from arXiv:2508.04151v1. -/
public theorem tsum_paperfolding_two_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
        ∑' n : ℕ, (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      -((2 : ℝ) ^ (2 * k - 1) / (2 * k).factorial) * Real.pi ^ (2 * k + 1) *
        ((|chapter5EulerEven k| : ℤ) : ℝ) := by
  let s := 2 * k + 1
  have hs : 1 < s := by dsimp [s]; omega
  have hsplit := pfterm_split s hs
  have hdiff := odd_difference k hk
  change progression s 1 - progression s 3 = _ at hdiff
  change ((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) * ∑' n, pfterm s n =
    -((2 : ℝ) ^ (2 * k - 1) / (2 * k).factorial) * Real.pi ^ s *
      ((|chapter5EulerEven k| : ℤ) : ℝ)
  have h2s0 : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hkey : ((2 : ℝ) ^ s - 1) * ∑' n, pfterm s n
      = (2 : ℝ) ^ s * (progression s 3 - progression s 1) := by
    field_simp at hsplit ⊢
    linear_combination hsplit
  have hC : ((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k))
      = 2 ^ (2 * k) * ((2 : ℝ) ^ s - 1) := by
    have hs_eq : s = 2 * k + 1 := rfl
    rw [hs_eq, show 4 * k + 1 = 2 * k + (2 * k + 1) by omega, pow_add]
    ring
  have hD : progression s 3 - progression s 1
      = -(progression s 1 - progression s 3) := by ring
  have hpred : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  conv_lhs => rw [hC, mul_assoc, hkey, hD, hdiff]
  dsimp only [s]
  simp only [pow_succ (2 : ℝ) (2 * k)]
  rw [← hpred]
  field_simp

end MetaMathlibExt
