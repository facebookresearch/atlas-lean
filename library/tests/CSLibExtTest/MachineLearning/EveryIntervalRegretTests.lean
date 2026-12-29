/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.EveryIntervalRegret
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for regret on every interval of time

* The interval `[3, 12)` is the union of the covering intervals `[3, 4)`, `[4, 8)` and `[8, 12)`,
  of lengths `1`, `4` and `4`, and `1 + 2 + 2 = 5 ≤ (2 + √2) √9`.
* One round: `[q, q + 1)` is the covering interval of length `1` that begins at `q`.
* Round `1` lies in `1` covering interval and round `12` in `4`.
* In round `1` the meta-learner puts all its mass on the copy on `[1, 2)` and has its loss.
* The covering interval `[4, 8)`: the regret of the meta-learner against its copy is at most
  `2 (1 + 2 log 13)`.
* A change of comparator at a round unknown to the learner: the two bounds on the two parts add up.
-/

namespace CSLibExtTest.MachineLearning.EveryIntervalRegret

open Cslib.MachineLearning.EveryIntervalRegret Finset Real

/-- **The interval $[3, 12)$ is the union of the consecutive covering intervals $[3, 4)$,
$[4, 8)$ and $[8, 12)$, and the square roots of their lengths add up to
$5 \le (2 + \sqrt 2) \sqrt 9$.** -/
theorem three_to_twelve :
    IsCoveringChain 3 [0, 2, 2] ∧ ([0, 2, 2].map (2 ^ ·)).sum = 9 ∧
      ([0, 2, 2].map fun k => √((2 : ℝ) ^ k)).sum = 5 ∧ (5 : ℝ) ≤ (2 + √2) * √9 := by
  have h4 : √((2 : ℝ) ^ 2) = 2 := by rw [sqrt_sq (by norm_num)]
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩,
    by decide, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, sqrt_one, h4]
    norm_num
  · rw [h9]; nlinarith [sqrt_nonneg (2 : ℝ)]

/-- **For $q \ge 1$, the interval $[q, q + 1)$ of one round is the covering interval of length
$1$ that begins at $q$.** -/
theorem one_round {q : ℕ} (hq : 1 ≤ q) :
    IsCoveringChain q [0] ∧ ([0].map (2 ^ ·)).sum = 1 :=
  ⟨⟨hq, by simp, trivial⟩, by simp⟩

/-- **Round $1$ lies in exactly $1$ covering interval and round $12$ in exactly $4$.** -/
theorem rounds_one_and_twelve :
    ((range 2 ×ˢ range 2).filter
      (fun J => 1 ≤ J.2 ∧ 1 ∈ coveringInterval J.1 J.2)).card = 1 ∧
    ((range 13 ×ˢ range 13).filter
      (fun J => 1 ≤ J.2 ∧ 12 ∈ coveringInterval J.1 J.2)).card = 4 := by
  refine ⟨?_, ?_⟩
  · have h := (covering_intervals_containing (t := 1) le_rfl).2.2
    simpa using h
  · have h := (covering_intervals_containing (t := 12) (by norm_num)).2.2
    have hlog : Nat.log 2 12 = 3 := by decide
    rw [hlog] at h
    simpa using h

/-- **In round $1$ the meta-learner puts the mass $1$ on the copy on the covering interval
$[1, 2)$, and its loss is the loss of that copy.** -/
theorem round_one (ℓ : ℕ × ℕ → ℕ → ℝ) :
    metaLaw (metaWeights ℓ 1) 1 0 = 1 ∧ metaLoss ℓ 1 = ℓ (0, 1) 1 := by
  have hW : metaWeights ℓ 1 = fun _ => 1 := by
    funext J
    simp only [metaWeights]
    refine ite_eq_right_iff.2 fun ⟨_, hmem⟩ => ?_
    simp only [coveringInterval, mem_Ico] at hmem
    nlinarith [Nat.one_le_two_pow (n := J.1)]
  have hpos : 0 < intervalRate 0 := lt_min (by norm_num) (by norm_num)
  have hlaw : metaLaw (metaWeights ℓ 1) 1 0 = 1 := by
    simp only [metaLaw, hW, Nat.log_one_right, zero_add, range_one, sum_singleton, pow_zero,
      Nat.div_one, mul_one]
    exact div_self hpos.ne'
  refine ⟨hlaw, ?_⟩
  simp only [metaLoss, metaRoundLoss, Nat.log_one_right, zero_add, range_one, sum_singleton,
    pow_zero, Nat.div_one, hlaw, one_mul]

/-- **On the covering interval $[4, 8)$, for losses in $[0, 1]$ on the covering intervals that
contain the rounds $1, \dots, 7$, the regret of the meta-learner against the copy on $[4, 8)$ is
at most $2 (1 + 2 \log 13)$.** -/
theorem covering_interval_4_8 {ℓ : ℕ × ℕ → ℕ → ℝ}
    (hℓ : ∀ t, 1 ≤ t → t < 8 → ∀ j ≤ Nat.log 2 t, ℓ (j, t / 2 ^ j) t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ Ico 4 8, (metaLoss ℓ t - ℓ (2, 1) t) ≤ 2 * (1 + 2 * log 13) := by
  have h := (regret_on_covering_interval (k := 2) (i := 1) le_rfl (by simpa using hℓ)).2
  have h4 : √((2 : ℝ) ^ 2) = 2 := by rw [sqrt_sq (by norm_num)]
  have hI : coveringInterval 2 1 = Ico 4 8 := by decide
  rw [hI, h4] at h
  norm_num at h
  rw [sum_sub_distrib]
  linarith

/-- **A change of comparator at a round unknown to the learner.** For $q \ge 1$, $m$ and $n$,
losses in $[0, 1]$ on the covering intervals that contain the rounds $1, \dots, q + m + n - 1$, a
comparator $c$ on $[q, q + m)$ and a comparator $c'$ on $[q + m, q + m + n)$, and copies whose
regret on every covering interval $J$ of $2^k$ rounds inside either part is at most
$C \sqrt{2^k}$ against the comparator of that part, $C \ge 0$, the regret of the meta-learner on
$[q, q + m + n)$ against $c$ followed by $c'$ is at most
$(2 + \sqrt 2)(C + 1 + 2 \log(2 s - 1))(\sqrt m + \sqrt n)$, with $s = q + m + n - 1$. -/
theorem change_of_comparator {ℓ : ℕ × ℕ → ℕ → ℝ} {q m n : ℕ} (hq : 1 ≤ q) (c c' : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hℓ : ∀ t, 1 ≤ t → t < q + m + n →
      ∀ j ≤ Nat.log 2 t, ℓ (j, t / 2 ^ j) t ∈ Set.Icc (0 : ℝ) 1)
    (hbase : ∀ k i, 1 ≤ i → q ≤ i * 2 ^ k → (i + 1) * 2 ^ k ≤ q + m →
      ∑ t ∈ coveringInterval k i, (ℓ (k, i) t - c t) ≤ C * √(2 ^ k))
    (hbase' : ∀ k i, 1 ≤ i → q + m ≤ i * 2 ^ k → (i + 1) * 2 ^ k ≤ q + m + n →
      ∑ t ∈ coveringInterval k i, (ℓ (k, i) t - c' t) ≤ C * √(2 ^ k)) :
    ∑ t ∈ Ico q (q + m), (metaLoss ℓ t - c t) +
        ∑ t ∈ Ico (q + m) (q + m + n), (metaLoss ℓ t - c' t) ≤
      (2 + √2) * (C + 1 + 2 * log (((2 * (q + m + n - 1) - 1 : ℕ) : ℝ))) * (√m + √n) := by
  have h1 := regret_on_every_interval hq c hC (fun t ht1 ht j hj => hℓ t ht1 (by omega) j hj)
    hbase
  have h2 := regret_on_every_interval (q := q + m) (n := n) (by omega) c' hC hℓ hbase'
  have hlog : log (((2 * (q + m - 1) - 1 : ℕ) : ℝ)) ≤
      log (((2 * (q + m + n - 1) - 1 : ℕ) : ℝ)) := by
    rcases Nat.eq_zero_or_pos (2 * (q + m - 1) - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, log_zero]; exact log_natCast_nonneg _
    · exact log_le_log (by exact_mod_cast hpos) (by exact_mod_cast (by omega))
  have hm := sqrt_nonneg (m : ℝ)
  have hs2 : 0 ≤ 2 + √2 := by positivity
  have hL := log_natCast_nonneg (2 * (q + m + n - 1) - 1)
  have hL' := log_natCast_nonneg (2 * (q + m - 1) - 1)
  have h1' : ∑ t ∈ Ico q (q + m), (metaLoss ℓ t - c t) ≤
      (2 + √2) * (C + 1 + 2 * log (((2 * (q + m + n - 1) - 1 : ℕ) : ℝ))) * √m := by
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ hm
    apply mul_le_mul_of_nonneg_left _ hs2
    linarith
  rw [show q + m + n - 1 = q + m + n - 1 from rfl] at h2
  nlinarith

end CSLibExtTest.MachineLearning.EveryIntervalRegret
