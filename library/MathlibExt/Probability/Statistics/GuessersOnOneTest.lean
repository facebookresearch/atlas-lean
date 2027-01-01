/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Field

/-!
# Guessers on one test

Can a submission climb a public leaderboard of yes/no questions by guessing alone?

**Setting.** A public test has $n$ questions, each with answer true or false, and a fixed key. A
guesser answers each question by an independent fair coin; its score, the number of its right
answers, is reported. A guesser whose score is below one half is replaced by its opposite, every
answer reversed; a guesser whose score is exactly one half is kept. The final submission answers
each question by the majority of $k$ corrected guessers, $k$ odd.

* `score`: the number of right answers of a list.
* `corrected`: the list reversed when its score is below one half, kept otherwise.
* `majority`: the strict majority of votes.
* `edge`: the edge $\delta_n = \binom{n-1}{\lfloor (n-1)/2 \rfloor}/2^n$ of one corrected guesser.
* `corrected_guesser`: one corrected guesser has score $\max(s, n - s)$, is right on each question
  with probability $1/2 + \delta_n$, and has mean score $1/2 + \delta_n$.
* `majority_of_corrected`: the majority of $k$ corrected guessers is right on each question with
  probability $M_k(1/2 + \delta_n)$, and this is its mean score, where $M_k(q)$ is the probability
  that the majority of $k$ independent votes, each true with probability $q$, is true.
* `new_question`: on a question outside the test the majority of the corrected guessers is right
  with probability exactly $1/2$.
* `majority_gain_bounds`: $M_k(1/2) = 1/2$ and
  $s_k d (1 - 4d^2)^{(k-1)/2} \le M_k(1/2 + d) - 1/2 \le s_k d$ for $0 \le d \le 1/2$, with
  $s_k = k \binom{k-1}{(k-1)/2}/2^{k-1}$.

**Reading.** The reported scores alone let one build a submission that scores well on the test and
knows nothing: on a new question it is right with probability $1/2$. The score of each guesser is
used once, only to decide whether to reverse it. For $n = 100$ the mean score is $\approx 0.5398$
for one corrected guesser, $\approx 0.6066$ for the majority of $11$ and $\approx 0.7890$ for the
majority of $101$, while the best of the $101$ corrected guessers has the mean score
$\approx 0.6367$; for $n = 1000$ and $k = 101$ the majority has $\approx 0.6003$ and the best single
guesser $\approx 0.5435$ (computed exactly, not formalized). For $k$ large and much smaller than $n$
the gain of the majority over one half is $\approx \sqrt{k/n}/\pi$ (not formalized). Not claimed:
anything on the law of the final score, schemes that choose later submissions from earlier scores,
or rounded scores.

## References

* D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation with
  applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read;
  unverified).
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press (2003) (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §17.2, p. 345 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.GuessersOnOneTest

open Finset

/-- **Score of a list of answers.** For a key $t$ and a list $g$ of $n$ answers true or false, the
score is the number of questions $i$ with $g_i = t_i$.

Source: introduced here. -/
def score {n : ℕ} (t g : Fin n → Bool) : ℕ := (univ.filter fun i => g i = t i).card

/-- **Correction by the score.** A list $g$ whose score $s$ against the key $t$ is below one half,
$2s < n$, is replaced by its opposite, every answer reversed; a list whose score is at least one
half, exactly one half included, is kept.

Source: introduced here. -/
def corrected {n : ℕ} (t g : Fin n → Bool) : Fin n → Bool :=
  if 2 * score t g < n then fun i => !g i else g

/-- **Strict majority of votes.** For $k$ votes true or false, the majority is true when more than
half of the votes are true, and false otherwise; a tie, possible only for even $k$, gives false.

Source: introduced here. -/
def majority {k : ℕ} (b : Fin k → Bool) : Bool :=
  decide (k < 2 * (univ.filter fun j => b j = true).card)

/-- **Edge of one corrected guesser.** For $n$ questions the edge is
$\delta_n = \binom{n-1}{\lfloor (n-1)/2 \rfloor}/2^n$. For $n = 0$ the formula, read with
$0 - 1 = 0$, gives $1$; only $n \ge 1$ is used.

Source: introduced here. -/
noncomputable def edge (n : ℕ) : ℝ := ((n - 1).choose ((n - 1) / 2) : ℝ) / 2 ^ n

/-! ### Counting answers by their score -/

-- A sum over the answers to `m` questions of a function of the score is a binomial sum.
private theorem sum_score_eq {m : ℕ} (t' : Fin m → Bool) (F : ℕ → ℝ) :
    ∑ x : Fin m → Bool, F (score t' x) = ∑ s ∈ range (m + 1), (m.choose s : ℝ) * F s := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun x => univ.filter fun i => x i = t' i
      invFun := fun A i => if i ∈ A then t' i else !t' i
      left_inv := fun x => by
        funext i
        cases hx : x i <;> cases ht : t' i <;> simp [hx, ht]
      right_inv := fun A => by
        ext i
        by_cases h : i ∈ A <;> simp [h] }
  calc ∑ x : Fin m → Bool, F (score t' x) = ∑ x, F (e x).card := rfl
    _ = ∑ A : Finset (Fin m), F A.card := e.sum_comp (fun A => F A.card)
    _ = _ := by
      have h := sum_powerset_apply_card F (x := (univ : Finset (Fin m)))
      simp only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact h

-- The score with one answer singled out.
private theorem score_insertNth {m : ℕ} (t : Fin (m + 1) → Bool) (i : Fin (m + 1)) (b : Bool)
    (x : Fin m → Bool) :
    score t (Fin.insertNth i b x : Fin (m + 1) → Bool) =
      (if b = t i then 1 else 0) + score (fun j => t (i.succAbove j)) x := by
  simp only [score, card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

-- The score of the opposite answers.
private theorem score_not {n : ℕ} (t g : Fin n → Bool) :
    score t (fun i => !g i) = n - score t g := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => g i = t i)
  rw [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun i => (!g i) = t i) = univ.filter fun i => ¬ g i = t i := by
    ext i
    cases hg : g i <;> cases ht : t i <;> simp [hg, ht]
  simp only [score, e]
  omega

-- The number of answers whose corrected answer to question `i` is right.
private theorem count_right {m : ℕ} (t : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    ∑ g : Fin (m + 1) → Bool, (if corrected t g i = t i then (1 : ℝ) else 0) =
      2 ^ m + (m.choose (m / 2) : ℝ) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type, sum_comm]
  have hinner : ∀ x : Fin m → Bool, ∑ b : Bool, (if corrected t
      ((Fin.insertNthEquiv (fun _ => Bool) i) (b, x)) i = t i then (1 : ℝ) else 0) =
      1 + if score (fun j => t (i.succAbove j)) x = m / 2 then 1 else 0 := by
    intro x
    set s' := score (fun j => t (i.succAbove j)) x with hs'
    have key : ((if 2 * (1 + s') < m + 1 then 0 else 1) + (if 2 * s' < m + 1 then 1 else 0) : ℝ) =
        1 + if s' = m / 2 then 1 else 0 := by
      split_ifs <;> first | (exfalso; omega) | norm_num
    have hc : ∀ b, corrected t (Fin.insertNth i b x : Fin (m + 1) → Bool) i =
        if 2 * ((if b = t i then 1 else 0) + s') < m + 1 then !b else b := by
      intro b
      simp only [corrected, score_insertNth, ← hs']
      split_ifs <;> simp [Fin.insertNth_apply_same]
    rw [← key, Fintype.sum_bool]
    simp only [Fin.insertNthEquiv_apply, hc]
    cases ht : t i <;>
      simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add,
        Order.lt_add_one_iff, Bool.not_true, Bool.not_false, Bool.ite_true_right,
        Bool.ite_false_right, Bool.or_false, Bool.and_true, Bool.not_eq_eq_eq_not,
        decide_eq_true_eq, decide_eq_false_iff_not, not_le, add_left_inj] <;>
      split_ifs <;> first | (exfalso; omega) | norm_num
  rw [sum_congr rfl fun x _ => hinner x, sum_score_eq _ (fun s => 1 + if s = m / 2 then 1 else 0)]
  simp only [mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range]
  rw [ite_eq_left_iff.2 fun h => absurd (by omega) h]
  congr 1
  exact_mod_cast Nat.sum_range_choose m

-- The score as a sum over the questions.
private theorem score_eq_sum {n : ℕ} (t g : Fin n → Bool) :
    (score t g : ℝ) = ∑ i, if g i = t i then (1 : ℝ) else 0 := by
  simp only [score, card_filter]
  push_cast
  rfl

/-- **On a test of $n \ge 1$ questions a random guesser corrected by its score is right on each
question with probability $1/2 + \delta_n$, and this is its mean score.** Let $n \ge 1$ and fix a
key $t$ of $n$ answers true or false. A guesser $g$ is uniform over the $2^n$ lists of answers, that
is, it answers every question by an independent fair coin. It is reversed when its score $s$ is
below one half, $2s < n$; a guesser whose score is exactly one half is kept. With
$\delta_n = \binom{n-1}{\lfloor (n-1)/2 \rfloor}/2^n$:

1. the corrected score is $\max(s, n - s)$, for every guess $g$;
2. on each question the corrected answer is right with probability $1/2 + \delta_n$;
3. the mean of the corrected score divided by $n$ is $1/2 + \delta_n$;
4. $0 < \delta_n \le 1/2$.

Probabilities and means are taken over the $2^n$ equally likely guesses. For $n = 1$ the edge is
$1/2$ and every corrected guesser is right; both facts are proved in the tests.

Source: derived here, except that the mean score in item 3, through
$\max(s, n - s) = n/2 + |s - n/2|$, is De Moivre's formula for the mean absolute deviation of the
binomial law with probability $1/2$, as given in D. Berend and A. Kontorovich, *A sharp estimate of
the binomial mean absolute deviation with applications*, Statistics and Probability Letters 83
(2013), 1254–1259, §1, eq. (1) (not read; unverified). No novelty is claimed. -/
theorem corrected_guesser {n : ℕ} (hn : 1 ≤ n) (t : Fin n → Bool) :
    (∀ g, score t (corrected t g) = max (score t g) (n - score t g)) ∧
    (∀ i, (∑ g : Fin n → Bool, if corrected t g i = t i then (1 : ℝ) else 0) / 2 ^ n =
      1 / 2 + edge n) ∧
    (∑ g : Fin n → Bool, (score t (corrected t g) : ℝ) / n) / 2 ^ n = 1 / 2 + edge n ∧
    0 < edge n ∧ edge n ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hedge : edge (m + 1) = (m.choose (m / 2) : ℝ) / 2 ^ (m + 1) := by
    simp [edge]
  have hq : ∀ i, (∑ g : Fin (m + 1) → Bool, if corrected t g i = t i then (1 : ℝ) else 0) /
      2 ^ (m + 1) = 1 / 2 + edge (m + 1) := by
    intro i
    rw [count_right, hedge, pow_succ]
    field_simp
  refine ⟨fun g => ?_, hq, ?_, ?_, ?_⟩
  · -- the corrected score is the larger of the two scores
    unfold corrected
    split_ifs with h
    · rw [score_not, max_eq_right (by omega)]
    · rw [max_eq_left (by omega)]
  · -- the mean score is the mean over the questions
    have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [score_eq_sum, ← sum_div]
    rw [sum_comm, div_div, mul_comm, ← div_div, sum_div, sum_congr rfl fun i _ => hq i]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [hedge]
    have : (0 : ℝ) < m.choose (m / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self m 2)
    positivity
  · rw [hedge, div_le_iff₀ (by positivity), pow_succ]
    have : (m.choose (m / 2) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m (m / 2)
    linarith

/-! ### Majorities -/

-- The weight of `k` votes as a function of their number of `true` votes.
private theorem prod_votes {k : ℕ} (q : ℝ) (b : Fin k → Bool) :
    ∏ j, (if b j then q else 1 - q) =
      q ^ score (fun _ => true) b * (1 - q) ^ (k - score (fun _ => true) b) := by
  rw [prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j => b j = true)
  rw [card_univ, Fintype.card_fin] at h
  simp only [score]
  congr 2
  omega

-- The majority of `k` weighted votes is a binomial tail.
private theorem sum_majority {k : ℕ} (q : ℝ) :
    (∑ b : Fin k → Bool, (∏ j, if b j then q else 1 - q) * if majority b then 1 else 0) =
      ProbabilityTheory.binomTail k (k / 2 + 1) q := by
  have e : ∀ b : Fin k → Bool, (∏ j, if b j then q else 1 - q) * (if majority b then 1 else 0) =
      (fun s => q ^ s * (1 - q) ^ (k - s) * if k < 2 * s then 1 else 0)
        (score (fun _ => true) b) := by
    intro b
    simp only [prod_votes, majority, score, decide_eq_true_eq]
  rw [sum_congr rfl fun b _ => e b,
    sum_score_eq (fun _ => true) (fun s => q ^ s * (1 - q) ^ (k - s) * if k < 2 * s then 1 else 0),
    ProbabilityTheory.binomTail]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun s _ => by ring
  ext s
  simp only [mem_filter, mem_range, mem_Icc]
  omega

-- For an odd number of votes the majority is `a` exactly when more than half the votes are `a`.
private theorem majority_eq_iff {k : ℕ} (hk : Odd k) (c : Fin k → Bool) (a : Bool) :
    majority c = a ↔ k < 2 * (univ.filter fun j => c j = a).card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j => c j = true)
  rw [card_univ, Fintype.card_fin] at h
  have hf : (univ.filter fun j => ¬ c j = true) = univ.filter fun j => c j = false := by
    ext j
    simp
  rw [hf] at h
  obtain ⟨m, rfl⟩ := hk
  cases a
  · simp only [majority, decide_eq_false_iff_not]
    omega
  · simp only [majority, decide_eq_true_eq]

-- Reversing every vote reverses an odd majority.
private theorem majority_not {k : ℕ} (hk : Odd k) (b : Fin k → Bool) :
    majority (fun j => !b j) = !majority b := by
  have h1 := (majority_eq_iff hk (fun j => !b j) (!majority b)).2
  apply h1
  have h2 := (majority_eq_iff hk b (majority b)).1 rfl
  have e : (univ.filter fun j => (!b j) = !majority b) = univ.filter fun j => b j = majority b := by
    ext j
    simp
  rw [e]
  exact h2

-- A sum over `k` independent objects of a function of one Boolean feature of each.
private theorem sum_fiber {α : Type*} [Fintype α] {k : ℕ} (r : α → Bool)
    (F : (Fin k → Bool) → ℝ) :
    ∑ G : Fin k → α, F (fun j => r (G j)) =
      ∑ b : Fin k → Bool, F b * ∏ j, ∑ a : α, if r a = b j then (1 : ℝ) else 0 := by
  have h1 : ∀ G : Fin k → α, F (fun j => r (G j)) =
      ∑ b : Fin k → Bool, F b * ∏ j, (if r (G j) = b j then (1 : ℝ) else 0) := by
    intro G
    rw [sum_eq_single (fun j => r (G j))]
    · simp
    · intro b _ hb
      have : ∃ j, r (G j) ≠ b j := by
        by_contra h
        push Not at h
        exact hb (funext fun j => (h j).symm)
      obtain ⟨j, hj⟩ := this
      rw [prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero]
    · simp
  rw [sum_congr rfl fun G _ => h1 G, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, Fintype.prod_sum (fun j a => if r a = b j then (1 : ℝ) else 0)]

/-- **On a test of $n \ge 1$ questions with an odd number $k$ of corrected guessers, the majority is
right on each question with probability $M_k(1/2 + \delta_n)$, and this is its mean score.** Let
$n \ge 1$, let $k$ be odd, and fix a key $t$ of $n$ answers true or false. Take $k$ independent
guessers, each uniform over the $2^n$ lists of answers and each reversed when its own score is below
one half, $2s < n$. The final submission answers each question by the majority of the $k$ corrected
answers. Let $\delta_n = \binom{n-1}{\lfloor (n-1)/2 \rfloor}/2^n$ and
$M_k(q) = \sum_{j > k/2} \binom{k}{j} q^j (1 - q)^{k - j}$.

1. For every real $q$, the weighted sum of $\prod_j w(b_j)$, with $w(\mathrm{true}) = q$ and
   $w(\mathrm{false}) = 1 - q$, over the lists $b$ of $k$ votes true or false whose majority is
   true, equals $M_k(q)$; for $0 \le q \le 1$ it is the probability that the majority of $k$
   independent votes, each true with probability $q$, is true.
2. On each question the final answer is right with probability $M_k(1/2 + \delta_n)$.
3. The mean of the final score divided by $n$ is $M_k(1/2 + \delta_n)$.

Probabilities and means in items 2 and 3 are taken over the $2^{nk}$ equally likely sets of guesses.
The answers of one corrected guesser to different questions are not independent when $n \ge 2$ (not
formalized), so nothing is claimed here on the law of the final score, only on its mean and on each
question.

Source: derived here, except that the form of item 1 for $0 \le q \le 1$, the error probability of
majority decoding of a repetition code of odd length as a binomial upper tail, is known: D. J. C.
MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003)
(not read; unverified); Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §17.2, p. 345 (not read; unverified), which uses majority voting
for binary repetition and expresses its bit error as a binomial upper tail in the worked channel
with crossover 0.11. No novelty is claimed. -/
theorem majority_of_corrected {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k) (t : Fin n → Bool) :
    (∀ q : ℝ, (∑ b : Fin k → Bool, (∏ j, if b j then q else 1 - q) *
      if majority b then 1 else 0) = ProbabilityTheory.binomTail k (k / 2 + 1) q) ∧
    (∀ i, (∑ G : Fin k → Fin n → Bool,
      if majority (fun j => corrected t (G j) i) = t i then (1 : ℝ) else 0) / 2 ^ (n * k) =
        ProbabilityTheory.binomTail k (k / 2 + 1) (1 / 2 + edge n)) ∧
    (∑ G : Fin k → Fin n → Bool,
      (score t (fun i => majority fun j => corrected t (G j) i) : ℝ) / n) / 2 ^ (n * k) =
        ProbabilityTheory.binomTail k (k / 2 + 1) (1 / 2 + edge n) := by
  obtain ⟨-, hq, -, -, -⟩ := corrected_guesser hn t
  have hper : ∀ i, (∑ G : Fin k → Fin n → Bool,
      if majority (fun j => corrected t (G j) i) = t i then (1 : ℝ) else 0) / 2 ^ (n * k) =
        ProbabilityTheory.binomTail k (k / 2 + 1) (1 / 2 + edge n) := by
    intro i
    set q := 1 / 2 + edge n with hqdef
    set r : (Fin n → Bool) → Bool := fun g => decide (corrected t g i = t i) with hr
    have hF : ∀ G : Fin k → Fin n → Bool,
        (if majority (fun j => corrected t (G j) i) = t i then (1 : ℝ) else 0) =
          (fun b : Fin k → Bool => if majority b then (1 : ℝ) else 0) (fun j => r (G j)) := by
      intro G
      have e1 := majority_eq_iff hk (fun j => corrected t (G j) i) (t i)
      have e2 := majority_eq_iff hk (fun j => r (G j)) true
      have e3 : (univ.filter fun j => r (G j) = true) =
          univ.filter fun j => corrected t (G j) i = t i := by
        ext j
        simp [hr]
      rw [e3] at e2
      by_cases h : majority (fun j => corrected t (G j) i) = t i
      · simp only [h, ↓reduceIte, e2.2 (e1.1 h)]
      · have h' : ¬ majority (fun j => r (G j)) = true := fun h' => h (e1.2 (e2.1 h'))
        simp only [h, h', ↓reduceIte, Bool.false_eq_true]
    have htrue : ∑ g : Fin n → Bool, (if r g = true then (1 : ℝ) else 0) = 2 ^ n * q := by
      have := hq i
      simp only [hr, decide_eq_true_eq]
      field_simp at this ⊢
      linarith
    have hall : ∑ g : Fin n → Bool, ((if r g = true then (1 : ℝ) else 0) +
        if r g = false then 1 else 0) = 2 ^ n := by
      have e : ∀ g : Fin n → Bool, ((if r g = true then (1 : ℝ) else 0) +
          if r g = false then 1 else 0) = 1 := fun g => by cases r g <;> simp
      simp only [e, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have hfalse : ∑ g : Fin n → Bool, (if r g = false then (1 : ℝ) else 0) = 2 ^ n * (1 - q) := by
      rw [sum_add_distrib, htrue] at hall
      linarith
    have hprod : ∀ b : Fin k → Bool, ∏ j, (∑ g : Fin n → Bool, if r g = b j then (1 : ℝ) else 0) =
        2 ^ (n * k) * ∏ j, (if b j then q else 1 - q) := by
      intro b
      have e : ∀ j, (∑ g : Fin n → Bool, if r g = b j then (1 : ℝ) else 0) =
          2 ^ n * (if b j then q else 1 - q) := by
        intro j
        cases b j
        · simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        · simp only [htrue, ↓reduceIte]
      rw [prod_congr rfl fun j _ => e j, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← pow_mul]
    rw [sum_congr rfl fun G _ => hF G, sum_fiber r (fun b => if majority b then (1 : ℝ) else 0)]
    simp only [hprod]
    have hfac : ∑ b : Fin k → Bool, (if majority b then (1 : ℝ) else 0) *
        (2 ^ (n * k) * ∏ j, if b j then q else 1 - q) =
        2 ^ (n * k) * ∑ b : Fin k → Bool, (∏ j, if b j then q else 1 - q) *
          if majority b then 1 else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [hfac, sum_majority q]
    field_simp
  refine ⟨sum_majority, hper, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  simp only [score_eq_sum, ← sum_div]
  rw [sum_comm, div_div, mul_comm, ← div_div, sum_div, sum_congr rfl fun i _ => hper i]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Although the guessers are corrected, the majority of an odd number of them answers a question
outside the test rightly with probability exactly $1/2$.** Let $k$ be odd and fix a key $t$ of the
$n$ questions of the test, for any $n \ge 0$. Each of $k$ independent guessers answers the test and
one new question, all $2^{n+1}$ lists of answers being equally likely. A guesser whose score on the
test is below one half has all its answers reversed, its answer to the new question included. Then,
for each value $a$, the majority of the $k$ corrected answers to the new question equals $a$ with
probability $1/2$; in particular it is right with probability $1/2$, whatever the right answer to
the new question.

Source: derived here. No novelty is claimed. -/
theorem new_question {n k : ℕ} (hk : Odd k) (t : Fin n → Bool) (a : Bool) :
    (∑ G : Fin k → (Fin n → Bool) × Bool,
      if majority (fun j => if 2 * score t (G j).1 < n then !(G j).2 else (G j).2) = a
        then (1 : ℝ) else 0) / 2 ^ ((n + 1) * k) = 1 / 2 := by
  set c : (Fin n → Bool) × Bool → Bool := fun x => if 2 * score t x.1 < n then !x.2 else x.2
    with hc
  -- reversing the answers to the new question
  let φ : (Fin k → (Fin n → Bool) × Bool) ≃ (Fin k → (Fin n → Bool) × Bool) :=
    { toFun := fun G j => ((G j).1, !(G j).2)
      invFun := fun G j => ((G j).1, !(G j).2)
      left_inv := fun G => by funext j; simp
      right_inv := fun G => by funext j; simp }
  have hflip : ∀ G, majority (fun j => c (φ G j)) = !majority (fun j => c (G j)) := by
    intro G
    have e : (fun j => c (φ G j)) = fun j => !c (G j) := by
      funext j
      simp only [hc, φ, Equiv.coe_fn_mk]
      split_ifs <;> simp
    rw [e, majority_not hk]
  have hsym : ∑ G : Fin k → (Fin n → Bool) × Bool,
      (if majority (fun j => c (G j)) = a then (1 : ℝ) else 0) =
      ∑ G : Fin k → (Fin n → Bool) × Bool,
        (if majority (fun j => c (G j)) = !a then (1 : ℝ) else 0) := by
    rw [← φ.sum_comp]
    refine sum_congr rfl fun G _ => ?_
    rw [hflip]
    cases majority (fun j => c (G j)) <;> cases a <;> simp
  have htot : ∑ G : Fin k → (Fin n → Bool) × Bool,
      ((if majority (fun j => c (G j)) = a then (1 : ℝ) else 0) +
        if majority (fun j => c (G j)) = !a then 1 else 0) = 2 ^ ((n + 1) * k) := by
    have e : ∀ G : Fin k → (Fin n → Bool) × Bool,
        ((if majority (fun j => c (G j)) = a then (1 : ℝ) else 0) +
          if majority (fun j => c (G j)) = !a then 1 else 0) = 1 := fun G => by
      cases majority (fun j => c (G j)) <;> cases a <;> simp
    simp only [e, sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    rw [← pow_succ, ← pow_mul]
  rw [sum_add_distrib, ← hsym] at htot
  have h2 : ∑ G : Fin k → (Fin n → Bool) × Bool,
      (if majority (fun j => c (G j)) = a then (1 : ℝ) else 0) = 2 ^ ((n + 1) * k) / 2 := by
    linarith
  simp only [hc] at h2
  rw [h2]
  field_simp

/-- **For an odd number $k = 2m + 1$ of votes and $0 \le d \le 1/2$, the gain $M_k(1/2 + d) - 1/2$
of the majority lies between $s_k d (1 - 4d^2)^m$ and $s_k d$.** Here
$M_k(q) = \sum_{j > k/2} \binom{k}{j} q^j (1 - q)^{k - j}$ is the probability that the majority of
$k$ independent votes, each true with probability $q$, is true, and $s_k = k \binom{2m}{m}/2^{2m}$.

1. $M_k(1/2) = 1/2$.
2. $s_k d (1 - 4d^2)^m \le M_k(1/2 + d) - 1/2$.
3. $M_k(1/2 + d) - 1/2 \le s_k d$.

The upper bound is linear in $d$, and for $k = 1$ both bounds equal $d$. For the edge $d = \delta_n$
of one corrected guesser on $n$ questions and $k$ much smaller than $n$ the factor $(1 - 4d^2)^m$ is
close to $1$, and with $s_k \approx \sqrt{2k/\pi}$ and $\delta_n \approx 1/\sqrt{2\pi n}$ the gain
is $\approx \sqrt{k/n}/\pi$ for large $k$ (not formalized).

Source: derived here. No novelty is claimed. -/
theorem majority_gain_bounds (m : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    ProbabilityTheory.binomTail (2 * m + 1) (m + 1) (1 / 2) = 1 / 2 ∧
    (2 * m + 1) * ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * d * (1 - 4 * d ^ 2) ^ m ≤
      ProbabilityTheory.binomTail (2 * m + 1) (m + 1) (1 / 2 + d) - 1 / 2 ∧
    ProbabilityTheory.binomTail (2 * m + 1) (m + 1) (1 / 2 + d) - 1 / 2 ≤
      (2 * m + 1) * ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * d := by
  have hk : Odd (2 * m + 1) := ⟨m, rfl⟩
  -- the majority of fair votes is right with probability `1/2`
  have hhalf : ProbabilityTheory.binomTail (2 * m + 1) (m + 1) (1 / 2) = 1 / 2 := by
    have h := sum_majority (k := 2 * m + 1) (1 / 2)
    rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega] at h
    rw [← h]
    have hw : ∀ b : Fin (2 * m + 1) → Bool, ∏ j, (if b j then (1 / 2 : ℝ) else 1 - 1 / 2) =
        (1 / 2) ^ (2 * m + 1) := by
      intro b
      have e : ∀ j, (if b j then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun j => by
        split_ifs <;> norm_num
      rw [prod_congr rfl fun j _ => e j, prod_const, card_univ, Fintype.card_fin]
    simp only [hw, ← mul_sum]
    let φ : (Fin (2 * m + 1) → Bool) ≃ (Fin (2 * m + 1) → Bool) :=
      { toFun := fun b j => !b j, invFun := fun b j => !b j,
        left_inv := fun b => by funext j; simp, right_inv := fun b => by funext j; simp }
    have hsym : ∑ b : Fin (2 * m + 1) → Bool, (if majority b then (1 : ℝ) else 0) =
        ∑ b : Fin (2 * m + 1) → Bool, (if majority b then (0 : ℝ) else 1) := by
      rw [← φ.sum_comp]
      refine sum_congr rfl fun b _ => ?_
      change (if majority (fun j => !b j) then (1 : ℝ) else 0) = _
      rw [majority_not hk]
      cases majority b <;> simp
    have htot : ∑ b : Fin (2 * m + 1) → Bool,
        ((if majority b then (1 : ℝ) else 0) + if majority b then 0 else 1) = 2 ^ (2 * m + 1) := by
      have e : ∀ b : Fin (2 * m + 1) → Bool,
          ((if majority b then (1 : ℝ) else 0) + if majority b then 0 else 1) = 1 := fun b => by
        cases majority b <;> simp
      simp only [e, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [sum_add_distrib, ← hsym] at htot
    have h2 : ∑ b : Fin (2 * m + 1) → Bool, (if majority b then (1 : ℝ) else 0) =
        2 ^ (2 * m + 1) / 2 := by
      linarith
    rw [h2]
    field_simp
    rw [← mul_pow]
    norm_num
  -- the derivative of the majority
  set f := ProbabilityTheory.binomTail (2 * m + 1) (m + 1) with hf
  set s := (2 * m + 1) * ((2 * m).choose m : ℝ) / 2 ^ (2 * m) with hs
  have hderiv : ∀ p : ℝ, HasDerivAt f (s * (1 - 4 * (p - 1 / 2) ^ 2) ^ m) p := by
    intro p
    have h := ProbabilityTheory.hasDerivAt_binomTail (n := 2 * m + 1) (k := m + 1) (by omega)
      (by omega) p
    convert h using 1
    rw [show 2 * m + 1 - 1 = 2 * m by omega, show m + 1 - 1 = m by omega,
      show 2 * m + 1 - (m + 1) = m by omega, hs,
      show 1 - 4 * (p - 1 / 2) ^ 2 = 2 ^ 2 * (p * (1 - p)) by ring, mul_pow, ← pow_mul, mul_pow]
    field_simp
    push_cast
    ring
  refine ⟨hhalf, ?_⟩
  rcases hd0.eq_or_lt with rfl | hdpos
  · rw [add_zero, hhalf]
    simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun p => s * (1 - 4 * (p - 1 / 2) ^ 2) ^ m) (by linarith : (1 / 2 : ℝ) < 1 / 2 + d)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  rw [hhalf, show 1 / 2 + d - 1 / 2 = d by ring] at hslope
  have hξ1 : 0 < ξ - 1 / 2 := by linarith [hξ.1]
  have hξ2 : ξ - 1 / 2 < d := by linarith [hξ.2]
  have hA : 0 ≤ 1 - 4 * d ^ 2 := by nlinarith
  have hB : 1 - 4 * d ^ 2 ≤ 1 - 4 * (ξ - 1 / 2) ^ 2 := by nlinarith
  have hC : 1 - 4 * (ξ - 1 / 2) ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ s := by positivity
  have hlow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hB m) hs0
  have hup := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) (hA.trans hB) hC) hs0
  have heq : f (1 / 2 + d) - 1 / 2 = s * (1 - 4 * (ξ - 1 / 2) ^ 2) ^ m * d := by
    rw [hslope]
    field_simp
  rw [heq]
  constructor
  · nlinarith
  · nlinarith

end MathlibExt.Probability.Statistics.GuessersOnOneTest
