/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.FrequencyAfterSuccess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the frequency of successes after successes

* A fair coin flipped $3$ and $4$ times: the mean fraction of heads after a head, over the sequences
  with a head before the last flip, is `5/12` and `17/42`.
* Two flips with $0 < p \le 1$: this mean fraction is `p`. Heads for sure ($p = 1$): it is `1`.
* The ratio of the mean counts of heads after a head and of flips after a head is `p`, for `p > 0`.
* Three flips with two heads: the fractions add up to `3/2`, half the number `3` of sequences.
* The sequence head, tail, tail has fraction `0`.
-/

namespace MathlibExtTest.Probability.Statistics.FrequencyAfterSuccess

open MathlibExt.Probability.Statistics.FrequencyAfterSuccess Finset

/-- **For $3$ independent flips of a fair coin, the mean fraction of heads among the flips that come
right after a head, over the sequences with a head among the first two flips, is $5/12$.** -/
theorem fair_coin_n3 :
    (∑ x : Fin 3 → Bool, seqWeight (1 / 2) x * freqAfterHeads x) /
      ∑ x : Fin 3 → Bool, seqWeight (1 / 2) x * (if 1 ≤ earlyHeads x then 1 else 0) = 5 / 12 := by
  rw [(bias_freqAfterHeads (n := 3) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num

/-- **For $4$ independent flips of a fair coin, the mean fraction of heads among the flips that come
right after a head, over the sequences with a head among the first three flips, is $17/42$.** -/
theorem fair_coin_n4 :
    (∑ x : Fin 4 → Bool, seqWeight (1 / 2) x * freqAfterHeads x) /
      ∑ x : Fin 4 → Bool, seqWeight (1 / 2) x * (if 1 ≤ earlyHeads x then 1 else 0) =
        17 / 42 := by
  rw [(bias_freqAfterHeads (n := 4) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num

/-- **For two independent flips with head probability $0 < p \le 1$, the mean fraction of heads
after a head, over the sequences whose first flip is a head, is $p$.** -/
theorem two_flips {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ x : Fin 2 → Bool, seqWeight p x * freqAfterHeads x) /
      ∑ x : Fin 2 → Bool, seqWeight p x * (if 1 ≤ earlyHeads x then 1 else 0) = p :=
  (bias_freqAfterHeads (n := 2) le_rfl hp0 hp1).2.2.2 (Or.inl rfl)

/-- **For $n \ge 2$ flips that are heads for sure ($p = 1$), the mean fraction of heads after a head
is $1$.** -/
theorem sure_heads {n : ℕ} (hn : 2 ≤ n) :
    (∑ x : Fin n → Bool, seqWeight 1 x * freqAfterHeads x) /
      ∑ x : Fin n → Bool, seqWeight 1 x * (if 1 ≤ earlyHeads x then 1 else 0) = 1 :=
  (bias_freqAfterHeads hn one_pos le_rfl).2.2.2 (Or.inr rfl)

/-- **For $n \ge 2$ and every real $p > 0$, the weighted sum of the number of heads right after a
head divided by that of the number of heads among the first $n - 1$ flips is $p$; for $p \le 1$
these are the mean numbers for independent flips with head probability $p$.** -/
theorem ratio_of_means {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    (∑ x : Fin n → Bool, seqWeight p x * headPairs x) /
      ∑ x : Fin n → Bool, seqWeight p x * earlyHeads x = p := by
  obtain ⟨-, -, -, hN, hD, -⟩ := sum_seqWeight hn p
  rw [hN, hD]
  have hn0 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

/-- **For $3$ flips, the $3$ sequences with $2$ heads have fractions of heads after a head adding up
to $3/2$, half their number.** -/
theorem three_flips_two_heads :
    (univ.filter fun x : Fin 3 → Bool => heads x = 2).card = 3 ∧
      ∑ x ∈ univ.filter (fun x : Fin 3 → Bool => heads x = 2), freqAfterHeads x = 3 / 2 := by
  have hc : (univ.filter fun x : Fin 3 → Bool => heads x = 2).card = 3 := by decide
  refine ⟨hc, ?_⟩
  rw [(sum_freqAfterHeads_heads_eq (n := 3) (by norm_num)).2.2.2 2 le_rfl, hc]
  norm_num

/-- **The sequence head, tail, tail has fraction $0$ of heads after a head.** -/
theorem one_head : freqAfterHeads (![true, false, false] : Fin 3 → Bool) = 0 :=
  (sum_freqAfterHeads_heads_eq (n := 3) (by norm_num)).2.2.1 _ (by decide)

end MathlibExtTest.Probability.Statistics.FrequencyAfterSuccess
