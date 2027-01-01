/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Order.BigOperators.LargestTerms
public import Mathlib.Analysis.Real.Sqrt

/-!
# Terms that decide a sum

Model A is ahead of model B on a benchmark: the margins $d_i$, score of A minus score of B on
question $i$, have a positive sum. How many questions must be left out before the lead is gone, and
how many margins must be reversed? Reversing a margin means replacing $d_i$ by $-d_i$.

* `wins`, `losses`: the numbers of questions with margin $1$ and with margin $-1$.
* `leave_out_iff_largest_sum`: for real margins of $n$ questions with total $D$ and every integer
  $0 \le k \le n$, leaving out some $k$ questions makes the sum at most $0$ exactly when $k$ largest
  margins sum to at least $D$; leaving out all questions always does.
* `leave_out_unit_margins`: for margins at most $1$ at least $D$ questions must be left out; for
  margins $-1$, $0$, $1$ with $W$ wins and $L$ losses the least number is $\max(W - L, 0)$, $W - L$
  wins tie the sum when $L \le W$, and $W - L + 1$ wins make it negative when $1 \le L \le W$.
* `reverse_margins`: for every integer $0 \le k \le n$, reversing some $k$ margins makes the sum at
  most $0$ exactly when twice the sum of $k$ largest margins is at least $D$; when the margins stay
  in $[-1, 1]$, at least $D/2$ of them must be changed before the sum is at most $0$; for margins
  $-1$, $0$, $1$ the least number of reversed margins is $\lceil (W - L)/2 \rceil$ when $L \le W$,
  and $0$ otherwise.
* `ratio_of_sign_statistic`: the signed ratio $(W - L)/(W + L)$ is $z/\sqrt{W + L}$ with
  $z = (W - L)/\sqrt{W + L}$, and for every upper bound on $z$ it is at most any $\varepsilon > 0$
  once $W + L$ is large enough.

**Reading.** The least number of questions to leave out is the least $k$ such that $k$ largest
margins sum to at least the total. For right and wrong answers let $m = W + L$, the number of
questions on which exactly one model is right. If $m > 0$ and $L \le W$, the least number of
questions to leave out is $W - L$; as a fraction of these $m$ questions, it is
$(W - L)/m = z/\sqrt{m}$, where $z = (W - L)/\sqrt{m}$ is the usual statistic of the sign test. For
example, $W = 5100$ and $L = 4900$ give $z = 2$: leaving out $200$ questions that A wins, a fraction
$1/50$, or reversing $100$ margins of such questions ties the comparison. These choices are made
after seeing the scores. The results are about the scores seen; they give no p-value and say nothing
on statistical significance.

Leaving out $k$ questions with the largest margins makes the remaining sum least among the sets of
$k$ questions. By contrast, with the $n$ margins fixed, if the omitted set is chosen uniformly from
all $k$-element subsets, where $0 \le k < n$, then each question is retained with probability
$1 - k/n$, so the expected remaining sum is $(1 - k/n) D$ (not formalized). This expectation does
not determine the probability of losing the lead.

If every question has two possible answers, one of them counted as right, the answers of the models
are fixed, and a right answer scores $1$ and a wrong one $0$, then switching the key of a question
reverses its margin. With more than two possible answers it need not: both answers can become wrong.
The formal statements are about margins, not about answer keys. Not claimed: that such a set is easy
to justify leaving out, the exact number of changed keys for questions with more than two answers,
statements on the law of $W - L$, clustered questions, or more than two models.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.TermsThatDecideASum

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Number of wins.** For real margins $d$ indexed by a finite set of questions, the number of
questions $i$ with $d_i = 1$.

Source: introduced here. -/
noncomputable def wins (d : ι → ℝ) : ℕ := #{i | d i = 1}

/-- **Number of losses.** For real margins $d$ indexed by a finite set of questions, the number of
questions $i$ with $d_i = -1$.

Source: introduced here. -/
noncomputable def losses (d : ι → ℝ) : ℕ := #{i | d i = -1}

-- The sum over the complement of a set is the total minus the sum over the set.
private theorem sum_compl_eq [DecidableEq ι] (d : ι → ℝ) (T : Finset ι) :
    ∑ i ∈ Tᶜ, d i = ∑ i, d i - ∑ i ∈ T, d i := by
  rw [← sum_compl_add_sum T d]
  ring

omit [Fintype ι] in
-- Terms of size at most one have a sum at most the number of terms.
private theorem sum_le_card_of_le_one (d : ι → ℝ) (hd : ∀ i, d i ≤ 1) (T : Finset ι) :
    ∑ i ∈ T, d i ≤ T.card := by
  have h := sum_le_card_nsmul T d 1 fun i _ => hd i
  simpa using h

omit [Fintype ι] in
-- For margins in `{-1, 0, 1}` the sum over a set is its number of wins minus its number of losses.
private theorem sum_eq_card_sub_card (d : ι → ℝ) (hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1)
    (T : Finset ι) : ∑ i ∈ T, d i = (#{i ∈ T | d i = 1} : ℝ) - #{i ∈ T | d i = -1} := by
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases hd i with h | h | h <;> simp [h] <;> norm_num

-- For margins in `{-1, 0, 1}` the total is the number of wins minus the number of losses.
private theorem sum_eq_wins_sub_losses (d : ι → ℝ) (hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) :
    ∑ i, d i = (wins d : ℝ) - losses d :=
  sum_eq_card_sub_card d hd univ

-- A set of `k` wins exists for every `k` up to the number of wins, and its sum is `k`.
private theorem exists_wins_subset (d : ι → ℝ) {k : ℕ} (hk : k ≤ wins d) :
    ∃ T : Finset ι, (∀ i ∈ T, d i = 1) ∧ T.card = k ∧ ∑ i ∈ T, d i = k := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (s := univ.filter fun i => d i = 1) hk
  have h1 : ∀ i ∈ T, d i = 1 := fun i hi => (mem_filter.1 (hT hi)).2
  refine ⟨T, h1, hcard, ?_⟩
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hcard]

/-- **A sum of real terms can be made at most $0$ by leaving out $k$ of its terms exactly when $k$
largest terms sum to at least the total.** Let $d_i$ be real numbers indexed by a finite set $Q$ of
$n$ elements, and let $D = \sum_{i \in Q} d_i$.

1. Leaving out all $n$ terms leaves the empty sum $0$: some set $T \subseteq Q$ of $n$ elements has
   $\sum_{i \notin T} d_i \le 0$.
2. Let $S \subseteq Q$ be a set of largest terms, that is $d_j \le d_i$ for all $i \in S$ and
   $j \notin S$, and let $k$ be its number of elements. Some set $T \subseteq Q$ of $k$ elements has
   $\sum_{i \notin T} d_i \le 0$ exactly when $D \le \sum_{i \in S} d_i$.

Source: derived here. -/
theorem leave_out_iff_largest_sum [DecidableEq ι] (d : ι → ℝ) :
    (∃ T : Finset ι, T.card = Fintype.card ι ∧ ∑ i ∈ Tᶜ, d i ≤ 0) ∧
    ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∉ S, d j ≤ d i) →
      ((∃ T : Finset ι, T.card = S.card ∧ ∑ i ∈ Tᶜ, d i ≤ 0) ↔ ∑ i, d i ≤ ∑ i ∈ S, d i) := by
  refine ⟨⟨univ, card_univ, by simp⟩, fun S hS => ⟨?_, fun h => ⟨S, rfl, ?_⟩⟩⟩
  · rintro ⟨T, hcard, hT⟩
    have hle := forall_sum_compl_le_iff_forall_le.2 hS T hcard
    rw [sum_compl_eq] at hle
    linarith
  · rw [sum_compl_eq]
    linarith

/-- **For real margins at most $1$, at least $D$ questions must be left out before the sum is at
most $0$, where $D$ is the total of the margins; for margins $-1$, $0$ or $1$ with $W$ wins and $L$
losses the least number of questions to leave out is $\max(W - L, 0)$, leaving out $W - L$ wins ties
the sum when $L \le W$, and $W - L + 1$ wins make it negative when $1 \le L \le W$.** Let $d_i$ be
real margins indexed by a finite set $Q$ of questions and $D = \sum_{i \in Q} d_i$.

1. If $d_i \le 1$ for every $i$, then every set $T \subseteq Q$ with $\sum_{i \notin T} d_i \le 0$
   has at least $D$ elements.
2. If every $d_i$ is $-1$, $0$ or $1$, let $W$ and $L$ be the numbers of questions with $d_i = 1$
   and with $d_i = -1$. The least number of elements of a set $T \subseteq Q$ with
   $\sum_{i \notin T} d_i \le 0$ is $W - L$ if $L \le W$, and $0$ otherwise.
3. In the same case, if $L \le W$, some set of $W - L$ questions with $d_i = 1$ has
   $\sum_{i \notin T} d_i = 0$.
4. In the same case, if $1 \le L \le W$, some set of $W - L + 1$ questions with $d_i = 1$ has
   $\sum_{i \notin T} d_i < 0$.

Source: derived here. -/
theorem leave_out_unit_margins [DecidableEq ι] (d : ι → ℝ) :
    ((∀ i, d i ≤ 1) → ∀ T : Finset ι, ∑ i ∈ Tᶜ, d i ≤ 0 → ∑ i, d i ≤ T.card) ∧
    ((∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      IsLeast {k | ∃ T : Finset ι, T.card = k ∧ ∑ i ∈ Tᶜ, d i ≤ 0} (wins d - losses d) ∧
      (losses d ≤ wins d → ∃ T : Finset ι, (∀ i ∈ T, d i = 1) ∧
        T.card = wins d - losses d ∧ ∑ i ∈ Tᶜ, d i = 0) ∧
      (1 ≤ losses d → losses d ≤ wins d → ∃ T : Finset ι, (∀ i ∈ T, d i = 1) ∧
        T.card = wins d - losses d + 1 ∧ ∑ i ∈ Tᶜ, d i < 0)) := by
  have bound : (∀ i, d i ≤ 1) → ∀ T : Finset ι, ∑ i ∈ Tᶜ, d i ≤ 0 → ∑ i, d i ≤ T.card := by
    intro h1 T hT
    rw [sum_compl_eq] at hT
    linarith [sum_le_card_of_le_one d h1 T]
  refine ⟨bound, fun hd => ?_⟩
  have hD := sum_eq_wins_sub_losses d hd
  have h1 : ∀ i, d i ≤ 1 := fun i => by rcases hd i with h | h | h <;> rw [h] <;> norm_num
  have equal : losses d ≤ wins d → ∃ T : Finset ι, (∀ i ∈ T, d i = 1) ∧
      T.card = wins d - losses d ∧ ∑ i ∈ Tᶜ, d i = 0 := by
    intro hLW
    obtain ⟨T, hT1, hcard, hsum⟩ := exists_wins_subset d (Nat.sub_le (wins d) (losses d))
    refine ⟨T, hT1, hcard, ?_⟩
    rw [sum_compl_eq, hsum, hD, Nat.cast_sub hLW]
    ring
  refine ⟨⟨?_, ?_⟩, equal, ?_⟩
  · by_cases hLW : losses d ≤ wins d
    · obtain ⟨T, -, hcard, hsum⟩ := equal hLW
      exact ⟨T, hcard, hsum.le⟩
    · refine ⟨∅, ?_, ?_⟩
      · simp only [card_empty]
        omega
      · have : (wins d : ℝ) < losses d := by exact_mod_cast (not_le.1 hLW)
        simp only [compl_empty, hD]
        linarith
  · rintro k ⟨T, rfl, hT⟩
    have h := bound h1 T hT
    rw [hD] at h
    have : wins d ≤ T.card + losses d := by
      exact_mod_cast (by linarith : (wins d : ℝ) ≤ T.card + losses d)
    omega
  · intro hL hLW
    obtain ⟨T, hT1, hcard, hsum⟩ :=
      exists_wins_subset d (show wins d - losses d + 1 ≤ wins d by omega)
    refine ⟨T, hT1, hcard, ?_⟩
    rw [sum_compl_eq, hsum, hD]
    push_cast [Nat.cast_sub hLW]
    linarith

/-- **Reversing the sign of the margins of $k$ questions can make a sum of real margins at most $0$
exactly when twice the sum of $k$ largest margins is at least the total $D$; for margins kept in
$[-1, 1]$ at least $D/2$ of them must be changed before the sum is at most $0$; and for margins
$-1$, $0$ or $1$ with $W$ wins and $L$ losses the least number of reversed margins is
$\lceil (W - L)/2 \rceil$ when $L \le W$, and $0$ otherwise.** Let $d_i$ be real margins indexed by
a finite set $Q$ of questions and $D = \sum_{i \in Q} d_i$. Reversing the margins of a set $T$, that
is replacing $d_i$ by $-d_i$ for $i \in T$, gives the sum
$\sum_{i \notin T} d_i - \sum_{i \in T} d_i$.

1. Let $S \subseteq Q$ be a set of largest margins, that is $d_j \le d_i$ for all $i \in S$ and
   $j \notin S$, and let $k$ be its number of elements. Some set $T$ of $k$ questions has
   $\sum_{i \notin T} d_i - \sum_{i \in T} d_i \le 0$ exactly when $D \le 2 \sum_{i \in S} d_i$.
2. Let $T \subseteq Q$ and let $d'$ be real margins with $d'_i = d_i$ for $i \notin T$, and
   $d_i \le 1$ and $d'_i \ge -1$ for $i \in T$. If $\sum_{i \in Q} d'_i \le 0$, then $D \le 2|T|$.
3. If every $d_i$ is $-1$, $0$ or $1$, let $W$ and $L$ be the numbers of questions with $d_i = 1$
   and with $d_i = -1$. The least number of elements of a set $T$ with
   $\sum_{i \notin T} d_i - \sum_{i \in T} d_i \le 0$ is $\lceil (W - L)/2 \rceil$ if $L \le W$, and
   $0$ otherwise.

Source: derived here. -/
theorem reverse_margins [DecidableEq ι] (d : ι → ℝ) :
    (∀ S : Finset ι, (∀ i ∈ S, ∀ j ∉ S, d j ≤ d i) →
      ((∃ T : Finset ι, T.card = S.card ∧ ∑ i ∈ Tᶜ, d i - ∑ i ∈ T, d i ≤ 0) ↔
        ∑ i, d i ≤ 2 * ∑ i ∈ S, d i)) ∧
    (∀ (d' : ι → ℝ) (T : Finset ι), (∀ i ∉ T, d' i = d i) → (∀ i ∈ T, d i ≤ 1) →
      (∀ i ∈ T, -1 ≤ d' i) → ∑ i, d' i ≤ 0 → ∑ i, d i ≤ 2 * T.card) ∧
    ((∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      IsLeast {k | ∃ T : Finset ι, T.card = k ∧ ∑ i ∈ Tᶜ, d i - ∑ i ∈ T, d i ≤ 0}
        ((wins d - losses d + 1) / 2)) := by
  have flip : ∀ T : Finset ι, ∑ i ∈ Tᶜ, d i - ∑ i ∈ T, d i = ∑ i, d i - 2 * ∑ i ∈ T, d i :=
    fun T => by rw [sum_compl_eq]; ring
  have general : ∀ (d' : ι → ℝ) (T : Finset ι), (∀ i ∉ T, d' i = d i) → (∀ i ∈ T, d i ≤ 1) →
      (∀ i ∈ T, -1 ≤ d' i) → ∑ i, d' i ≤ 0 → ∑ i, d i ≤ 2 * T.card := by
    intro d' T hout h1 h2 hsum
    have hc : ∑ i ∈ Tᶜ, d' i = ∑ i ∈ Tᶜ, d i :=
      sum_congr rfl fun i hi => hout i (mem_compl.1 hi)
    have hup : ∑ i ∈ T, d i ≤ T.card := by
      have h := sum_le_card_nsmul T d 1 h1
      simpa using h
    have hlow : -(T.card : ℝ) ≤ ∑ i ∈ T, d' i := by
      have h := card_nsmul_le_sum T d' (-1) h2
      simp only [nsmul_eq_mul, mul_neg, mul_one] at h
      exact h
    rw [← sum_compl_add_sum T d', hc] at hsum
    rw [← sum_compl_add_sum T d]
    linarith
  have bound : (∀ i, d i ≤ 1) → ∀ T : Finset ι, ∑ i ∈ Tᶜ, d i - ∑ i ∈ T, d i ≤ 0 →
      ∑ i, d i ≤ 2 * T.card := by
    intro h1 T hT
    refine general (fun i => if i ∈ T then -d i else d i) T (fun i hi => by simp [hi])
      (fun i _ => h1 i) (fun i hi => by simp only [hi, ↓reduceIte, neg_le_neg_iff]; exact h1 i) ?_
    rw [← sum_compl_add_sum T]
    have e1 : ∑ i ∈ Tᶜ, (if i ∈ T then -d i else d i) = ∑ i ∈ Tᶜ, d i :=
      sum_congr rfl fun i hi => by simp [mem_compl.1 hi]
    have e2 : ∑ i ∈ T, (if i ∈ T then -d i else d i) = -∑ i ∈ T, d i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by simp [hi]
    rw [e1, e2]
    linarith
  refine ⟨fun S hS => ⟨?_, fun h => ⟨S, rfl, ?_⟩⟩, general, fun hd => ?_⟩
  · rintro ⟨T, hcard, hT⟩
    have hle := sum_le_sum_of_forall_le_of_card_eq hS hcard
    rw [flip] at hT
    linarith
  · rw [flip]
    linarith
  · have hD := sum_eq_wins_sub_losses d hd
    have h1 : ∀ i, d i ≤ 1 := fun i => by rcases hd i with h | h | h <;> rw [h] <;> norm_num
    refine ⟨?_, ?_⟩
    · by_cases hLW : losses d ≤ wins d
      · obtain ⟨T, -, hcard, hsum⟩ :=
          exists_wins_subset d (show (wins d - losses d + 1) / 2 ≤ wins d by omega)
        refine ⟨T, hcard, ?_⟩
        rw [flip, hsum, hD]
        have : wins d ≤ losses d + 2 * ((wins d - losses d + 1) / 2) := by omega
        have : (wins d : ℝ) ≤ losses d + 2 * (((wins d - losses d + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      · refine ⟨∅, ?_, ?_⟩
        · simp only [card_empty]
          omega
        · have : (wins d : ℝ) < losses d := by exact_mod_cast (not_le.1 hLW)
          simp only [compl_empty, sum_empty, hD]
          linarith
    · rintro k ⟨T, rfl, hT⟩
      have h := bound h1 T hT
      rw [hD] at h
      have : wins d ≤ 2 * T.card + losses d := by
        exact_mod_cast (by linarith : (wins d : ℝ) ≤ 2 * T.card + losses d)
      omega

/-- **For natural numbers $W$ and $L$ the signed ratio $(W - L)/(W + L)$ equals $z/\sqrt{W + L}$
with $z = (W - L)/\sqrt{W + L}$, and for every upper bound $z_0$ on $z$ and every $\varepsilon > 0$
the ratio is at most $\varepsilon$ once $W + L$ is large enough.** Let $W$ and $L$ be natural
numbers; both ratios are read as $0$ when $W + L = 0$.

1. $\dfrac{W - L}{W + L} = \dfrac{z}{\sqrt{W + L}}$ with $z = \dfrac{W - L}{\sqrt{W + L}}$.
2. For all real $z_0$ and $\varepsilon > 0$ there is a natural number $M$ such that
   $(W - L)/(W + L) \le \varepsilon$ for all natural $W$ and $L$ with $W + L \ge M$ and
   $(W - L)/\sqrt{W + L} \le z_0$.

Source: derived here. -/
theorem ratio_of_sign_statistic :
    (∀ W L : ℕ, ((W : ℝ) - L) / (W + L) = ((W : ℝ) - L) / √((W : ℝ) + L) / √((W : ℝ) + L)) ∧
    ∀ z ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ W L : ℕ, M ≤ W + L →
      ((W : ℝ) - L) / √((W : ℝ) + L) ≤ z → ((W : ℝ) - L) / (W + L) ≤ ε := by
  have ident : ∀ W L : ℕ,
      ((W : ℝ) - L) / (W + L) = ((W : ℝ) - L) / √((W : ℝ) + L) / √((W : ℝ) + L) := by
    intro W L
    rw [div_div, Real.mul_self_sqrt (by positivity)]
  refine ⟨ident, fun z ε hε => ?_⟩
  refine ⟨⌈(max z 0 / ε) ^ 2⌉₊ + 1, fun W L hM hz => ?_⟩
  have hm : (0 : ℝ) < (W : ℝ) + L := by
    have : 1 ≤ W + L := le_trans (Nat.le_add_left 1 _) hM
    exact_mod_cast this
  have hs : 0 < √((W : ℝ) + L) := Real.sqrt_pos.2 hm
  have hbig : max z 0 / ε ≤ √((W : ℝ) + L) := by
    rw [← Real.sqrt_sq (div_nonneg (le_max_right z 0) hε.le)]
    apply Real.sqrt_le_sqrt
    have h1 : (max z 0 / ε) ^ 2 ≤ ⌈(max z 0 / ε) ^ 2⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(max z 0 / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ ((W + L : ℕ) : ℝ) := by exact_mod_cast hM
    push_cast at h2
    linarith
  rw [ident, div_le_iff₀ hs]
  calc ((W : ℝ) - L) / √((W : ℝ) + L) ≤ max z 0 := hz.trans (le_max_left z 0)
    _ = ε * (max z 0 / ε) := by field_simp
    _ ≤ ε * √((W : ℝ) + L) := mul_le_mul_of_nonneg_left hbig hε.le

end MathlibExt.Probability.Statistics.TermsThatDecideASum
