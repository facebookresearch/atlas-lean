/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import MathlibExt.Probability.FiniteProbability

/-!
# Sequential majority vote

To answer a question with two possible answers, a model is sampled `2k - 1` times and the majority
wins. Sampling one vote at a time and stopping as soon as one answer has `k` votes gives the same
answer and never takes more samples. The votes are `v : Fin (2k - 1) → Bool` (`true` for the right
answer), `rightVotes v t` counts the right votes among the first `t`, and `stopTime a b v` is the
first time `t` at which the first `t` votes contain `a` right votes or `b` wrong ones; the theorems
use `a = b = k`. Probabilities and expectations are sums over the `2^(2k - 1)` sequences, each
weighted by `∏_i w(v_i)` with `w(true) = p` and `w(false) = 1 - p` (`voteWeight`); the identities
hold for every real `p`, and they are statements on probabilities for `0 ≤ p ≤ 1`.

* `le_stopTime_and_iff`: for every sequence, `k ≤ T ≤ 2k - 1`, one answer has exactly `k` votes at
  time `T`, and it is the majority of the `2k - 1` votes.
* `sum_prod_mul_stopTime`: the probability that the majority is right, in its negative binomial
  and binomial forms; the mean of `T`, symmetric in `p` and `1 - p`; Wald's identities
  `p E T = E(right votes at T)` and `(1 - p) E T = E(wrong votes at T)`; and, for `p ∈ [0, 1]`,
  `E T ≤ min (2k - 1) (k / max p (1 - p))`.

## Proof outline

* The stopping time is studied for general thresholds `(a, b)` and `n ≥ a + b - 1` votes, by
  recursion on the first vote (`Fin.consEquiv`): after a right vote the later votes need
  `(a - 1, b)`, after a wrong one `(a, b - 1)`, and `T` grows by one.
* This gives, by induction on `n`, the structural facts of the first theorem, the law of `T`
  together with the answer that wins (the probability that the right answer wins at time `d` is
  `negBinomialTrialsPMF a p d` for `d < a + b`, through `negBinomialTrialsPMF_succ_succ`, and
  symmetrically for the wrong answer), Wald's identities and the binomial law of the number of
  right votes.
* The bound follows from Wald's identities, since at most `k` votes of each answer are counted at
  `T`.

## References

* A. Wald, *Sequential Analysis*, Wiley, 1947 (not read; unverified)
-/

@[expose] public section

open Finset MathlibExt.Probability

namespace Cslib.MachineLearning.VerifiableRewards.SequentialMajorityVote

/-! ### Definitions -/

-- The probability `p` of a right vote and `1 - p` of a wrong one.
@[nolint docBlame]
def voteWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

-- The number of right votes among the first `t` votes.
@[nolint docBlame]
def rightVotes {n : ℕ} (v : Fin n → Bool) (t : ℕ) : ℕ :=
  #{i : Fin n | (i : ℕ) < t ∧ v i = true}

-- A time at which `a` right votes or `t - (right votes) ≥ b` exists: the time `n + b`.
theorem exists_stop {n : ℕ} (a b : ℕ) (v : Fin n → Bool) :
    ∃ t, a ≤ rightVotes v t ∨ b ≤ t - rightVotes v t := by
  refine ⟨n + b, Or.inr ?_⟩
  have : rightVotes v (n + b) ≤ n := (card_filter_le _ _).trans (by simp)
  omega

-- The first time `t` at which the first `t` votes contain `a` right votes or `b` wrong ones; after
-- the last vote, each further unit of time counts as a wrong vote, so this time always exists.
@[nolint docBlame]
def stopTime {n : ℕ} (a b : ℕ) (v : Fin n → Bool) : ℕ := Nat.find (exists_stop a b v)

/-! ### Counting votes -/

section Counting

variable {n : ℕ}

-- No vote is counted before the first one.
private theorem rightVotes_zero (v : Fin n → Bool) : rightVotes v 0 = 0 := by
  simp [rightVotes]

-- At most `t` right votes are among the first `t` votes.
private theorem rightVotes_le (v : Fin n → Bool) (t : ℕ) : rightVotes v t ≤ t := by
  unfold rightVotes
  calc #{i : Fin n | (i : ℕ) < t ∧ v i = true} ≤ (range t).card := by
        refine card_le_card_of_injOn (fun i ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext h)
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi
        simpa using hi.1
    _ = t := card_range t

-- After a first vote `x`, the count shifts by one step.
private theorem rightVotes_cons (x : Bool) (v : Fin n → Bool) (t : ℕ) :
    rightVotes (Fin.cons x v : Fin (n + 1) → Bool) (t + 1) =
      (if x then 1 else 0) + rightVotes v t := by
  unfold rightVotes
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, true_and,
    add_lt_add_iff_right]

-- With no right vote needed, the vote stops at once.
private theorem stopTime_zero_left (b : ℕ) (v : Fin n → Bool) : stopTime 0 b v = 0 :=
  (Nat.find_eq_zero _).2 (Or.inl (Nat.zero_le _))

-- With no wrong vote needed, the vote stops at once.
private theorem stopTime_zero_right (a : ℕ) (v : Fin n → Bool) : stopTime a 0 v = 0 :=
  (Nat.find_eq_zero _).2 (Or.inr (Nat.zero_le _))

-- After a first vote `x`, the stopping time is one more than that of the later votes, with
-- one vote fewer needed for the answer `x`.
private theorem stopTime_cons (a b : ℕ) (x : Bool) (v : Fin n → Bool) :
    stopTime (a + 1) (b + 1) (Fin.cons x v : Fin (n + 1) → Bool) =
      stopTime (if x then a else a + 1) (if x then b + 1 else b) v + 1 := by
  unfold stopTime
  have h0 : ¬(a + 1 ≤ rightVotes (Fin.cons x v : Fin (n + 1) → Bool) 0 ∨
      b + 1 ≤ 0 - rightVotes (Fin.cons x v : Fin (n + 1) → Bool) 0) := by
    simp [rightVotes_zero]
  have hiff : ∀ t, (a + 1 ≤ rightVotes (Fin.cons x v : Fin (n + 1) → Bool) (t + 1) ∨
      b + 1 ≤ t + 1 - rightVotes (Fin.cons x v : Fin (n + 1) → Bool) (t + 1)) ↔
      ((if x then a else a + 1) ≤ rightVotes v t ∨
        (if x then b + 1 else b) ≤ t - rightVotes v t) := by
    intro t
    have := rightVotes_le v t
    rw [rightVotes_cons]
    cases x <;> simp <;> omega
  obtain ⟨t₀, ht₀⟩ := exists_stop (if x then a else a + 1) (if x then b + 1 else b) v
  rw [Nat.find_comp_succ _ ⟨t₀, (hiff t₀).2 ht₀⟩ h0]
  congr 1
  exact Nat.find_congr' (hiff _)

-- After a first vote `x`, the right votes at the stopping time.
private theorem rightVotes_cons_stopTime (a b : ℕ) (x : Bool) (v : Fin n → Bool) :
    rightVotes (Fin.cons x v : Fin (n + 1) → Bool)
        (stopTime (a + 1) (b + 1) (Fin.cons x v : Fin (n + 1) → Bool)) =
      (if x then 1 else 0) +
        rightVotes v (stopTime (if x then a else a + 1) (if x then b + 1 else b) v) := by
  rw [stopTime_cons, rightVotes_cons]

end Counting

/-! ### The stopping time, vote by vote -/

-- The stopping time, the counts at it and the majority, by induction on the number of votes.
private theorem stopTime_facts : ∀ (n a b : ℕ) (v : Fin n → Bool), a + b ≤ n + 1 →
    stopTime a b v ≤ a + b - 1 ∧ min a b ≤ stopTime a b v ∧
    rightVotes v (stopTime a b v) ≤ a ∧ stopTime a b v - rightVotes v (stopTime a b v) ≤ b ∧
    (rightVotes v (stopTime a b v) = a ∨ stopTime a b v - rightVotes v (stopTime a b v) = b) ∧
    (a + b = n + 1 → (a ≤ rightVotes v (stopTime a b v) ↔ a ≤ rightVotes v n))
  | n, 0, b, v, _ => by simp [stopTime_zero_left, rightVotes_zero]
  | n, a + 1, 0, v, h => by
    simp only [stopTime_zero_right, rightVotes_zero]
    refine ⟨by omega, by omega, by omega, by omega, by simp, fun h' ↦ ?_⟩
    have := rightVotes_le v n
    omega
  | 0, a + 1, b + 1, v, h => by omega
  | m + 1, a + 1, b + 1, v, h => by
    rw [← Fin.cons_self_tail v]
    have hR := rightVotes_cons_stopTime a b (v 0) (Fin.tail v)
    have hT := stopTime_cons a b (v 0) (Fin.tail v)
    have hRn := rightVotes_cons (v 0) (Fin.tail v) m
    rw [hR, hT, hRn]
    cases hv : v 0
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stopTime_facts m (a + 1) b (Fin.tail v) (by omega)
      have := rightVotes_le (Fin.tail v) (stopTime (a + 1) b (Fin.tail v))
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun h' ↦ h6 (by omega)⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stopTime_facts m a (b + 1) (Fin.tail v) (by omega)
      have := rightVotes_le (Fin.tail v) (stopTime a (b + 1) (Fin.tail v))
      simp only [↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun h' ↦ ?_⟩
      have := h6 (by omega)
      omega

/-- **Stopping when one answer has $k$ votes gives the same answer as all the $2k - 1$ votes, for
every sequence of votes.** Let $k \ge 1$ and let $v_1, \dots, v_{2k-1}$ be votes, each right or
wrong. Let $R_t$ be the number of right votes among the first $t$ votes, and $T$ the first time $t$
at which $R_t = k$ or $t - R_t = k$, that is, at which one answer has $k$ votes (for $k = 0$ there
are no votes, $T = R_T = 0$ and the statements are trivial). Then:

1. $k \le T$;
2. $T \le 2k - 1$;
3. at time $T$ one answer has exactly $k$ votes: $R_T = k$ or $T - R_T = k$;
4. the right answer has $k$ votes at time $T$ if and only if it has the majority of all the
   $2k - 1$ votes: $R_T \ge k$ if and only if $R_{2k-1} \ge k$.

Source: derived here. Background: A. Wald, *Sequential Analysis*, Wiley, 1947 (not read;
unverified). -/
theorem le_stopTime_and_iff (k : ℕ) (v : Fin (2 * k - 1) → Bool) :
    k ≤ stopTime k k v ∧ stopTime k k v ≤ 2 * k - 1 ∧
    (rightVotes v (stopTime k k v) = k ∨ stopTime k k v - rightVotes v (stopTime k k v) = k) ∧
    (k ≤ rightVotes v (stopTime k k v) ↔ k ≤ rightVotes v (2 * k - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [stopTime_zero_left, rightVotes_zero]
  obtain ⟨h1, h2, -, -, h5, h6⟩ := stopTime_facts (2 * k - 1) k k v (by omega)
  refine ⟨by simpa using h2, by omega, h5, h6 (by omega)⟩

/-! ### Expectations, vote by vote -/

open ProbabilityTheory

-- The expectation `∑_v ∏_i w(v_i) f(v)` over `n` independent votes.
private noncomputable def expect (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ v : Fin n → Bool, (∏ i, voteWeight p (v i)) * f v

-- The first vote is right with probability `p`.
private theorem expect_succ (p : ℝ) {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    expect p f = p * expect p (fun v ↦ f (Fin.cons true v)) +
      (1 - p) * expect p (fun v ↦ f (Fin.cons false v)) := by
  unfold expect
  rw [← (Fin.consEquiv (fun _ ↦ Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun v _ ↦ ?_ <;>
    simp [Fin.consEquiv, Fin.prod_univ_succ, voteWeight, mul_assoc]

-- The expectation of a constant.
private theorem expect_const (p : ℝ) : ∀ {n : ℕ} (c : ℝ), expect p (n := n) (fun _ ↦ c) = c
  | 0, c => by simp [expect]
  | n + 1, c => by
    rw [expect_succ, expect_const]
    ring

-- The probability that the right answer reaches its `a` votes first, at time `d`.
private noncomputable def probRight (p : ℝ) (a b d : ℕ) : ℝ :=
  if a = 0 then (if d = 0 then 1 else 0) else if d < a + b then negBinomialTrialsPMF a p d else 0

-- The probability that the wrong answer reaches its `b` votes first, at time `d`.
private noncomputable def probWrong (p : ℝ) (a b d : ℕ) : ℝ :=
  if a = 0 then 0 else if b = 0 then (if d = 0 then 1 else 0) else
    if d < a + b then negBinomialTrialsPMF b (1 - p) d else 0

-- The negative binomial mass with one success.
private theorem negBinomialTrialsPMF_one_succ (p : ℝ) (e : ℕ) :
    negBinomialTrialsPMF 1 p (e + 1) = p * (1 - p) ^ e := by
  simp [negBinomialTrialsPMF]

-- The first-vote recursion of `probRight`.
private theorem probRight_succ (p : ℝ) (a b e : ℕ) :
    p * probRight p a (b + 1) e + (1 - p) * probRight p (a + 1) b e =
      probRight p (a + 1) (b + 1) (e + 1) := by
  unfold probRight
  rcases a with _ | c
  · rcases e with _ | f
    · simp [negBinomialTrialsPMF]
    · simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, negBinomialTrialsPMF_one_succ]
      split_ifs <;> first | omega | ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [negBinomialTrialsPMF_succ_succ (by omega)]
    split_ifs <;> first | omega | ring

-- The first-vote recursion of `probWrong`.
private theorem probWrong_succ (p : ℝ) (a b e : ℕ) :
    p * probWrong p a (b + 1) e + (1 - p) * probWrong p (a + 1) b e =
      probWrong p (a + 1) (b + 1) (e + 1) := by
  unfold probWrong
  have h1 : ∀ e, negBinomialTrialsPMF 1 (1 - p) (e + 1) = (1 - p) * p ^ e := fun e ↦ by
    rw [negBinomialTrialsPMF_one_succ, sub_sub_cancel]
  rcases a with _ | c
  · rcases b with _ | d
    · rcases e with _ | f <;> simp [h1]
    · simp only [↓reduceIte, Nat.succ_ne_zero, mul_zero, zero_add]
      rw [negBinomialTrialsPMF_succ_succ (by omega), sub_sub_cancel]
      split_ifs with h₁ h₂
      · rw [negBinomialTrialsPMF_of_lt (r := d + 1 + 1) _ (by omega)]
        ring
      all_goals first | omega | ring
  · rcases b with _ | d
    · rcases e with _ | f
      · simp [negBinomialTrialsPMF]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero, h1]
        split_ifs <;> first | omega | ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [negBinomialTrialsPMF_succ_succ (by omega), sub_sub_cancel]
      split_ifs <;> first | omega | ring

-- The expectation of a function plus a constant.
private theorem expect_add_const (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    expect p (fun v ↦ f v + c) = expect p f + c := by
  have h := expect_const p (n := n) 1
  unfold expect at h ⊢
  simp only [mul_one] at h
  have hadd := FiniteProbability.expectation_add (fun v ↦ ∏ i, voteWeight p (v i)) f fun _ ↦ c
  rw [FiniteProbability.expectation_const h c] at hadd
  exact hadd

-- The law of the time at which the right answer reaches its `a` votes first.
private theorem expect_right (p : ℝ) : ∀ (n a b : ℕ), a + b ≤ n + 1 → ∀ d : ℕ,
    expect p (n := n) (fun v ↦ if stopTime a b v = d ∧ a ≤ rightVotes v (stopTime a b v)
      then 1 else 0) = probRight p a b d
  | n, 0, b, _, d => by
    simp only [stopTime_zero_left, rightVotes_zero, Nat.zero_le, and_true]
    rw [expect_const]
    simp [probRight, eq_comm]
  | n, a + 1, 0, _, d => by
    have h0 : ∀ v : Fin n → Bool, (if stopTime (a + 1) 0 v = d ∧
        a + 1 ≤ rightVotes v (stopTime (a + 1) 0 v) then (1 : ℝ) else 0) = 0 := fun v ↦ by
      rw [stopTime_zero_right, rightVotes_zero]
      simp
    simp only [h0]
    rw [expect_const]
    unfold probRight
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h
    · exact (negBinomialTrialsPMF_of_lt _ (by omega)).symm
    · rfl
  | 0, a + 1, b + 1, h, d => by omega
  | m + 1, a + 1, b + 1, h, d => by
    rw [expect_succ]
    rcases d with _ | e
    · simp only [stopTime_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
        ↓reduceIte, expect_const, mul_zero, add_zero]
      simp [probRight, negBinomialTrialsPMF_of_lt]
    have hT : ∀ v : Fin m → Bool,
        (if stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool) = e + 1 ∧
            a + 1 ≤ rightVotes (Fin.cons true v : Fin (m + 1) → Bool)
              (stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool))
          then (1 : ℝ) else 0) =
        if stopTime a (b + 1) v = e ∧ a ≤ rightVotes v (stopTime a (b + 1) v)
          then 1 else 0 := by
      intro v
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    have hF : ∀ v : Fin m → Bool,
        (if stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool) = e + 1 ∧
            a + 1 ≤ rightVotes (Fin.cons false v : Fin (m + 1) → Bool)
              (stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool))
          then (1 : ℝ) else 0) =
        if stopTime (a + 1) b v = e ∧ a + 1 ≤ rightVotes v (stopTime (a + 1) b v)
          then 1 else 0 := by
      intro v
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    simp only [hT, hF]
    rw [expect_right p m a (b + 1) (by omega) e, expect_right p m (a + 1) b (by omega) e,
      probRight_succ]

-- The law of the time at which the wrong answer reaches its `b` votes first.
private theorem expect_wrong (p : ℝ) : ∀ (n a b : ℕ), a + b ≤ n + 1 → ∀ d : ℕ,
    expect p (n := n) (fun v ↦ if stopTime a b v = d ∧ ¬a ≤ rightVotes v (stopTime a b v)
      then 1 else 0) = probWrong p a b d
  | n, 0, b, _, d => by
    simp only [stopTime_zero_left, rightVotes_zero, Nat.zero_le, not_true_eq_false, and_false,
      ↓reduceIte]
    rw [expect_const]
    simp [probWrong]
  | n, a + 1, 0, _, d => by
    simp only [stopTime_zero_right, rightVotes_zero, Nat.le_zero, Nat.succ_ne_zero,
      not_false_eq_true, and_true]
    rw [expect_const]
    simp [probWrong, eq_comm]
  | 0, a + 1, b + 1, h, d => by omega
  | m + 1, a + 1, b + 1, h, d => by
    rw [expect_succ]
    rcases d with _ | e
    · simp only [stopTime_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
        ↓reduceIte, expect_const, mul_zero, add_zero]
      simp [probWrong, negBinomialTrialsPMF_of_lt]
    have hT : ∀ v : Fin m → Bool,
        (if stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool) = e + 1 ∧
            ¬a + 1 ≤ rightVotes (Fin.cons true v : Fin (m + 1) → Bool)
              (stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool))
          then (1 : ℝ) else 0) =
        if stopTime a (b + 1) v = e ∧ ¬a ≤ rightVotes v (stopTime a (b + 1) v)
          then 1 else 0 := by
      intro v
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [↓reduceIte]
      split_ifs <;> first | rfl | omega
    have hF : ∀ v : Fin m → Bool,
        (if stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool) = e + 1 ∧
            ¬a + 1 ≤ rightVotes (Fin.cons false v : Fin (m + 1) → Bool)
              (stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool))
          then (1 : ℝ) else 0) =
        if stopTime (a + 1) b v = e ∧ ¬a + 1 ≤ rightVotes v (stopTime (a + 1) b v)
          then 1 else 0 := by
      intro v
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    simp only [hT, hF]
    rw [expect_wrong p m a (b + 1) (by omega) e, expect_wrong p m (a + 1) b (by omega) e,
      probWrong_succ]

-- Wald's identities: `p E T` is the mean number of right votes at the stopping time, and
-- `(1 - p) E T` the mean number of wrong ones.
private theorem expect_wald (p : ℝ) : ∀ (n a b : ℕ), a + b ≤ n + 1 →
    p * expect p (n := n) (fun v ↦ (stopTime a b v : ℝ)) =
      expect p (n := n) (fun v ↦ (rightVotes v (stopTime a b v) : ℝ)) ∧
    (1 - p) * expect p (n := n) (fun v ↦ (stopTime a b v : ℝ)) =
      expect p (n := n) (fun v ↦ ((stopTime a b v - rightVotes v (stopTime a b v) : ℕ) : ℝ))
  | n, 0, b, _ => by simp [stopTime_zero_left, rightVotes_zero, expect_const]
  | n, a + 1, 0, _ => by simp [stopTime_zero_right, rightVotes_zero, expect_const]
  | 0, a + 1, b + 1, h => by omega
  | m + 1, a + 1, b + 1, h => by
    obtain ⟨h1, h2⟩ := expect_wald p m a (b + 1) (by omega)
    obtain ⟨h3, h4⟩ := expect_wald p m (a + 1) b (by omega)
    have eTt : ∀ v : Fin m → Bool, (stopTime (a + 1) (b + 1)
        (Fin.cons true v : Fin (m + 1) → Bool) : ℝ) = stopTime a (b + 1) v + 1 := fun v ↦ by
      rw [stopTime_cons]
      push_cast
      simp
    have eTf : ∀ v : Fin m → Bool, (stopTime (a + 1) (b + 1)
        (Fin.cons false v : Fin (m + 1) → Bool) : ℝ) = stopTime (a + 1) b v + 1 := fun v ↦ by
      rw [stopTime_cons]
      push_cast
      simp
    have eRt : ∀ v : Fin m → Bool, (rightVotes (Fin.cons true v : Fin (m + 1) → Bool)
        (stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool)) : ℝ) =
          rightVotes v (stopTime a (b + 1) v) + 1 := fun v ↦ by
      rw [rightVotes_cons_stopTime]
      push_cast
      simp only [↓reduceIte]
      ring
    have eRf : ∀ v : Fin m → Bool, (rightVotes (Fin.cons false v : Fin (m + 1) → Bool)
        (stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool)) : ℝ) =
          rightVotes v (stopTime (a + 1) b v) := fun v ↦ by
      rw [rightVotes_cons_stopTime]
      simp
    have eWt : ∀ v : Fin m → Bool, ((stopTime (a + 1) (b + 1)
        (Fin.cons true v : Fin (m + 1) → Bool) - rightVotes (Fin.cons true v : Fin (m + 1) → Bool)
          (stopTime (a + 1) (b + 1) (Fin.cons true v : Fin (m + 1) → Bool)) : ℕ) : ℝ) =
        ((stopTime a (b + 1) v - rightVotes v (stopTime a (b + 1) v) : ℕ) : ℝ) := fun v ↦ by
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [↓reduceIte]
      congr 1
      omega
    have eWf : ∀ v : Fin m → Bool, ((stopTime (a + 1) (b + 1)
        (Fin.cons false v : Fin (m + 1) → Bool) - rightVotes (Fin.cons false v : Fin (m + 1) → Bool)
          (stopTime (a + 1) (b + 1) (Fin.cons false v : Fin (m + 1) → Bool)) : ℕ) : ℝ) =
        ((stopTime (a + 1) b v - rightVotes v (stopTime (a + 1) b v) : ℕ) : ℝ) + 1 := fun v ↦ by
      have := rightVotes_le v (stopTime (a + 1) b v)
      rw [rightVotes_cons_stopTime, stopTime_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← Nat.cast_add_one]
      congr 1
      omega
    rw [expect_succ, expect_succ, expect_succ]
    simp only [eTt, eTf, eRt, eRf, eWt, eWf, expect_add_const]
    constructor
    · linear_combination p * h1 + (1 - p) * h3
    · linear_combination p * h2 + (1 - p) * h4

-- The number of right votes among `n` has the binomial law.
private theorem expect_binomial (p : ℝ) : ∀ (n j : ℕ),
    expect p (n := n) (fun v ↦ if rightVotes v n = j then 1 else 0) =
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  | 0, j => by
    simp only [rightVotes_zero]
    rw [expect_const]
    rcases j with _ | j <;> simp
  | m + 1, j => by
    rw [expect_succ]
    simp only [rightVotes_cons, ↓reduceIte, Bool.false_eq_true, zero_add]
    rcases j with _ | i
    · have h0 : ∀ v : Fin m → Bool, (if 1 + rightVotes v m = 0 then (1 : ℝ) else 0) = 0 :=
        fun v ↦ by simp
      simp only [h0, expect_const, expect_binomial p m 0]
      simp [pow_succ]
      ring
    · have h1 : ∀ v : Fin m → Bool, (if 1 + rightVotes v m = i + 1 then (1 : ℝ) else 0) =
          if rightVotes v m = i then 1 else 0 := fun v ↦ by
        split_ifs <;> first | rfl | omega
      simp only [h1, expect_binomial p m i, expect_binomial p m (i + 1), Nat.choose_succ_succ,
        Nat.cast_add]
      rcases lt_or_ge i m with h | h
      · rw [show m - i = m - (i + 1) + 1 by omega, show m + 1 - (i + 1) = m - (i + 1) + 1 by omega]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < i + 1), show m + 1 - (i + 1) = m - i by omega]
        push_cast
        ring

-- The expectation of a finite sum is the sum of the expectations.
private theorem expect_sum (p : ℝ) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Bool) → ℝ) :
    expect p (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, expect p (f i) :=
  FiniteProbability.expectation_sum _ s f

-- The negative binomial mass at `k + j`.
private theorem negBinomialTrialsPMF_add {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (j : ℕ) :
    negBinomialTrialsPMF k p (k + j) = ((k - 1 + j).choose j : ℝ) * p ^ k * (1 - p) ^ j := by
  simp only [negBinomialTrialsPMF, show k ≤ k + j by omega, ↓reduceIte]
  rw [Nat.add_sub_cancel_left, show k + j - 1 = k - 1 + j by omega, Nat.choose_symm_add]

-- A sum over the times `d < 2k` of the negative binomial masses with `k` successes.
private theorem sum_range_negBinomialTrialsPMF {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (g : ℕ → ℝ) :
    ∑ d ∈ range (2 * k), g d * negBinomialTrialsPMF k p d =
      ∑ j ∈ range k, g (k + j) * (((k - 1 + j).choose j : ℝ) * p ^ k * (1 - p) ^ j) := by
  rw [two_mul, sum_range_add, sum_eq_zero fun d hd ↦ by
    rw [negBinomialTrialsPMF_of_lt _ (mem_range.1 hd), mul_zero], zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [negBinomialTrialsPMF_add hk]

-- The mean of the stopping time.
private theorem expect_stopTime {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    expect p (n := 2 * k - 1) (fun v ↦ (stopTime k k v : ℝ)) =
      ∑ j ∈ range k, ((k + j : ℕ) : ℝ) * ((k - 1 + j).choose j : ℝ) *
        (p ^ k * (1 - p) ^ j + (1 - p) ^ k * p ^ j) := by
  have hpt : ∀ v : Fin (2 * k - 1) → Bool, (stopTime k k v : ℝ) = ∑ d ∈ range (2 * k),
      (d : ℝ) * ((if stopTime k k v = d ∧ k ≤ rightVotes v (stopTime k k v) then 1 else 0) +
        (if stopTime k k v = d ∧ ¬k ≤ rightVotes v (stopTime k k v) then 1 else 0)) := by
    intro v
    have hT := (stopTime_facts (2 * k - 1) k k v (by omega)).1
    have e : ∀ d : ℕ, (d : ℝ) *
        ((if stopTime k k v = d ∧ k ≤ rightVotes v (stopTime k k v) then 1 else 0) +
          (if stopTime k k v = d ∧ ¬k ≤ rightVotes v (stopTime k k v) then 1 else 0)) =
        if stopTime k k v = d then (d : ℝ) else 0 := fun d ↦ by
      by_cases h : stopTime k k v = d
      · subst h
        by_cases h' : k ≤ rightVotes v (stopTime k k v)
        · simp [h']
        · simp [h']
      · simp [h]
    rw [sum_congr rfl fun d _ ↦ e d, sum_ite_eq]
    simp only [mem_range, show stopTime k k v < 2 * k by omega, ↓reduceIte]
  simp only [hpt]
  rw [expect_sum]
  have e2 : ∀ d ∈ range (2 * k), expect p (fun v : Fin (2 * k - 1) → Bool ↦ (d : ℝ) *
      ((if stopTime k k v = d ∧ k ≤ rightVotes v (stopTime k k v) then 1 else 0) +
        (if stopTime k k v = d ∧ ¬k ≤ rightVotes v (stopTime k k v) then 1 else 0))) =
      (d : ℝ) * negBinomialTrialsPMF k p d + (d : ℝ) * negBinomialTrialsPMF k (1 - p) d := by
    intro d hd
    have h1 := expect_right p (2 * k - 1) k k (by omega) d
    have h2 := expect_wrong p (2 * k - 1) k k (by omega) d
    have hk0 : k ≠ 0 := by omega
    have hdk : d < k + k := by have := mem_range.1 hd; omega
    simp only [probRight, probWrong, hk0, ↓reduceIte, hdk] at h1 h2
    unfold expect at h1 h2 ⊢
    rw [← h1, ← h2, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [sum_congr rfl e2, sum_add_distrib, sum_range_negBinomialTrialsPMF hk,
    sum_range_negBinomialTrialsPMF hk, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sub_sub_cancel]
  ring

/-- **Sequential majority vote: the same answer with at most $k/\max(p, 1 - p)$ samples on average,
instead of $2k - 1$.** Let $k \ge 1$ and let $p$ be a real number. For a set $S$ of sequences of
$2k - 1$ votes, each right or wrong, and a function $f$ of the sequence, let $P(S)$ and
$\mathbb E\, f$ be the sums of $\mathbf 1_S(v)$ and $f(v)$ over all sequences $v$, weighted by
$\prod_i w(v_i)$ with $w(\text{right}) = p$ and $w(\text{wrong}) = 1 - p$. For $0 \le p \le 1$ they
are the probability and the expectation when the votes are independent and each right with
probability $p$; the identities 1 to 6 hold for every real $p$. Let $R_t$ be the number of right
votes among the first $t$ votes, and $T$ the first time at which one answer has $k$ votes. Then:

1. $P(R_{2k-1} \ge k)$, the probability that the majority is right, is
   $\sum_{j=0}^{k-1} \binom{k-1+j}{j} p^k (1-p)^j$;
2. $P(R_{2k-1} \ge k) = \sum_{j=k}^{2k-1} \binom{2k-1}{j} p^j (1-p)^{2k-1-j}$;
3. $\mathbb E\, T = \sum_{j=0}^{k-1} (k + j) \binom{k-1+j}{j}
   \bigl(p^k (1-p)^j + (1-p)^k p^j\bigr)$;
4. $\mathbb E\, T$ is the same for $p$ and for $1 - p$;
5. $p\, \mathbb E\, T = \mathbb E\, R_T$, the mean number of right votes at time $T$;
6. $(1 - p)\, \mathbb E\, T = \mathbb E\,(T - R_T)$, the mean number of wrong votes at time $T$;
7. if $0 \le p \le 1$, then $\mathbb E\, R_T \le k$, $\mathbb E\,(T - R_T) \le k$ and
   $\mathbb E\, T \le \min\bigl(2k - 1, k/\max(p, 1 - p)\bigr)$: the sequential vote needs at most
   $k/\max(p, 1 - p)$ samples on average, instead of $2k - 1$.

Source: derived here. Background: A. Wald, *Sequential Analysis*, Wiley, 1947 (not read;
unverified). -/
theorem sum_prod_mul_stopTime {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
        (if k ≤ rightVotes v (2 * k - 1) then 1 else 0) =
      ∑ j ∈ range k, ((k - 1 + j).choose j : ℝ) * p ^ k * (1 - p) ^ j ∧
    ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
        (if k ≤ rightVotes v (2 * k - 1) then 1 else 0) =
      ∑ j ∈ Ico k (2 * k), ((2 * k - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (2 * k - 1 - j) ∧
    ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) * (stopTime k k v : ℝ) =
      ∑ j ∈ range k, ((k + j : ℕ) : ℝ) * ((k - 1 + j).choose j : ℝ) *
        (p ^ k * (1 - p) ^ j + (1 - p) ^ k * p ^ j) ∧
    ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight (1 - p) (v i)) * (stopTime k k v : ℝ) =
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) * (stopTime k k v : ℝ) ∧
    p * ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) * (stopTime k k v : ℝ) =
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
        (rightVotes v (stopTime k k v) : ℝ) ∧
    (1 - p) * ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) * (stopTime k k v : ℝ) =
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
        ((stopTime k k v - rightVotes v (stopTime k k v) : ℕ) : ℝ) ∧
    (0 ≤ p → p ≤ 1 →
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
          (rightVotes v (stopTime k k v) : ℝ) ≤ k ∧
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) *
          ((stopTime k k v - rightVotes v (stopTime k k v) : ℕ) : ℝ) ≤ k ∧
      ∑ v : Fin (2 * k - 1) → Bool, (∏ i, voteWeight p (v i)) * (stopTime k k v : ℝ) ≤
        min (2 * (k : ℝ) - 1) (k / max p (1 - p))) := by
  have hkk : k + k ≤ 2 * k - 1 + 1 := by omega
  have facts := fun v ↦ stopTime_facts (2 * k - 1) k k v hkk
  -- the majority
  have hmaj : ∀ v : Fin (2 * k - 1) → Bool,
      (if k ≤ rightVotes v (2 * k - 1) then (1 : ℝ) else 0) = ∑ d ∈ range (2 * k),
        (if stopTime k k v = d ∧ k ≤ rightVotes v (stopTime k k v) then 1 else 0) := by
    intro v
    obtain ⟨h1, -, -, -, -, h6⟩ := facts v
    simp only [ite_and]
    rw [sum_ite_eq]
    simp only [mem_range, show stopTime k k v < 2 * k by omega, ↓reduceIte]
    exact if_congr (h6 (by omega)).symm rfl rfl
  have hP1 : expect p (n := 2 * k - 1) (fun v ↦ if k ≤ rightVotes v (2 * k - 1) then 1 else 0) =
      ∑ j ∈ range k, ((k - 1 + j).choose j : ℝ) * p ^ k * (1 - p) ^ j := by
    simp only [hmaj]
    rw [expect_sum]
    have e : ∀ d ∈ range (2 * k), expect p (n := 2 * k - 1) (fun v ↦
        if stopTime k k v = d ∧ k ≤ rightVotes v (stopTime k k v) then 1 else 0) =
          1 * negBinomialTrialsPMF k p d := fun d hd ↦ by
      have hdk : d < k + k := by have := mem_range.1 hd; omega
      rw [expect_right p (2 * k - 1) k k hkk d]
      simp [probRight, show k ≠ 0 by omega, hdk]
    rw [sum_congr rfl e, sum_range_negBinomialTrialsPMF hk]
    exact sum_congr rfl fun j _ ↦ by ring
  have hP2 : expect p (n := 2 * k - 1) (fun v ↦ if k ≤ rightVotes v (2 * k - 1) then 1 else 0) =
      ∑ j ∈ Ico k (2 * k), ((2 * k - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (2 * k - 1 - j) := by
    have hpt : ∀ v : Fin (2 * k - 1) → Bool,
        (if k ≤ rightVotes v (2 * k - 1) then (1 : ℝ) else 0) =
          ∑ j ∈ Ico k (2 * k), if rightVotes v (2 * k - 1) = j then 1 else 0 := by
      intro v
      have := rightVotes_le v (2 * k - 1)
      rw [sum_ite_eq]
      simp only [mem_Ico]
      split_ifs <;> first | rfl | omega
    simp only [hpt]
    rw [expect_sum]
    exact sum_congr rfl fun j _ ↦ expect_binomial p (2 * k - 1) j
  have hW := expect_wald p (2 * k - 1) k k hkk
  -- the bounds
  have hbounds : 0 ≤ p → p ≤ 1 →
      expect p (n := 2 * k - 1) (fun v ↦ (rightVotes v (stopTime k k v) : ℝ)) ≤ k ∧
      expect p (n := 2 * k - 1)
          (fun v ↦ ((stopTime k k v - rightVotes v (stopTime k k v) : ℕ) : ℝ)) ≤ k ∧
      expect p (n := 2 * k - 1) (fun v ↦ (stopTime k k v : ℝ)) ≤
        min (2 * (k : ℝ) - 1) (k / max p (1 - p)) := by
    intro hp0 hp1
    have hw : ∀ v : Fin (2 * k - 1) → Bool, 0 ≤ ∏ i, voteWeight p (v i) := fun v ↦
      prod_nonneg fun i _ ↦ by unfold voteWeight; split_ifs <;> linarith
    have hle : ∀ (f : (Fin (2 * k - 1) → Bool) → ℝ) (c : ℝ), (∀ v, f v ≤ c) →
        expect p f ≤ c := fun f c hf ↦ by
      have := expect_const p (n := 2 * k - 1) c
      unfold expect at this ⊢
      rw [← this]
      exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hf v) (hw v)
    have hR : expect p (n := 2 * k - 1) (fun v ↦ (rightVotes v (stopTime k k v) : ℝ)) ≤ k :=
      hle _ _ fun v ↦ by exact_mod_cast (facts v).2.2.1
    have hWk : expect p (n := 2 * k - 1)
        (fun v ↦ ((stopTime k k v - rightVotes v (stopTime k k v) : ℕ) : ℝ)) ≤ k :=
      hle _ _ fun v ↦ by exact_mod_cast (facts v).2.2.2.1
    refine ⟨hR, hWk, le_min (hle _ _ fun v ↦ ?_) ?_⟩
    · have := (facts v).1
      have h2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← h2]
      exact_mod_cast (by omega : stopTime k k v ≤ 2 * k - 1)
    · have hmax : 0 < max p (1 - p) := by
        rcases le_total p (1 - p) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      rw [le_div_iff₀ hmax]
      rcases le_total p (1 - p) with h | h
      · rw [max_eq_right h, mul_comm, hW.2]
        exact hWk
      · rw [max_eq_left h, mul_comm, hW.1]
        exact hR
  have hsym : expect (1 - p) (n := 2 * k - 1) (fun v ↦ (stopTime k k v : ℝ)) =
      expect p (n := 2 * k - 1) (fun v ↦ (stopTime k k v : ℝ)) := by
    rw [expect_stopTime hk, expect_stopTime hk, sub_sub_cancel]
    exact sum_congr rfl fun j _ ↦ by ring
  exact ⟨hP1, hP2, expect_stopTime hk p, hsym, hW.1, hW.2, hbounds⟩

end Cslib.MachineLearning.VerifiableRewards.SequentialMajorityVote
