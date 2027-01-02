/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The best number of accepting checks

An answer is checked $m$ times by a verifier that makes mistakes, and it is accepted when at least
$k$ of the checks accept it. Which $k$ is best? Is it the majority?

The verifier accepts a right answer with probability $T$ and a wrong one with probability $F$, where
$0 < F < T < 1$, and the $m$ checks of one answer are independent. Let $T_k$ and $F_k$ be the
probabilities that at least $k$ of the $m$ checks accept a right and a wrong answer; $k = 0$ accepts
every answer and $k = m + 1$ accepts none. The value of the rule is $U_k = \alpha T_k - \beta F_k$,
where $\alpha > 0$ is the gain of an accepted right answer times the share of right answers and
$\beta > 0$ is the cost of an accepted wrong answer times the share of wrong ones: $U_k$ is the
expected gain per answer, a rejected answer counting $0$. Let $D = \log\frac{T(1 - F)}{F(1 - T)}$,
which is positive.

* `votesValue`: the value $U_k$.
* `voteShare`: the share $s = \log\frac{1 - F}{1 - T} / D$.
* `voteOffset`: the correction $c = \log(\beta/\alpha)/D$ for unequal gain and cost.
* `bestVotes`: $K = \min(m + 1, \lceil ms + c \rceil_+)$, the least natural number $k \ge ms + c$,
  cut at $m + 1$.
* `value_of_votes`: $U_k$ is the value of the rule that needs $k$ accepting checks, and
  $U_k - U_{k+1} = \binom{m}{k}\bigl(\alpha T^k (1 - T)^{m-k} - \beta F^k (1 - F)^{m-k}\bigr)$.
* `best_number_of_votes`: for $k \le m$, one more vote helps exactly when $k < ms + c$, so among $0,
  \dots, m + 1$ the best numbers of accepting checks are $K$ and, when $K = ms + c \le m$, also $K +
  1$, and no rule that looks at the whole list of verdicts, even a randomized one, has a larger
  value.
* `vote_share_between`: $F < s < T$, $s = 1/2$ exactly when $T + F = 1$, $s > 1/2$ exactly when
  $T + F > 1$, and $K/m$ tends to $s$ as $m$ grows.

**Reading.** The share of accepting checks to ask for lies between the two acceptance rates of the
verifier, and above one half for an indulgent verifier ($T + F > 1$). For a large number of checks a
majority vote of such a verifier accepts too many answers, and one half is the best limiting share
only for a verifier with as many false alarms as misses ($F = 1 - T$). For $T = 9/10$, $F = 1/5$,
$\alpha = \beta = 1$ and $m = 9$, the best rule asks for $6$ accepting checks and has the value
$\approx 0.98860$, against $\approx 0.97953$ for a majority of $5$. Nothing is claimed for dependent
checks, for several different verifiers, for unknown $T$ and $F$, or for the cost of the checks.

## References

* J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical
  hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933), 289–337 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.BestNumberOfVotes

open Finset Filter Topology ProbabilityTheory

/-- **The value of accepting an answer when at least $k$ of $m$ checks accept it.** Let $m$ and $k$
be natural numbers and $T$, $F$, $\alpha$, $\beta$ real numbers. For a real number $p$ write
$P_p(k) = \sum_{j=k}^{m} \binom{m}{j} p^j (1 - p)^{m-j}$, which for $0 \le p \le 1$ is the
probability that at least $k$ of $m$ independent checks accept, each with probability $p$. The value
is $U_k = \alpha P_T(k) - \beta P_F(k)$. When a verifier accepts a right answer with probability $T$
and a wrong one with probability $F$, $\alpha$ is the gain of an accepted right answer times the
share of right answers and $\beta$ is the cost of an accepted wrong answer times the share of wrong
ones, $U_k$ is the expected gain per answer of the rule that accepts an answer when at least $k$ of
$m$ independent checks accept it, a rejected answer counting $0$. The rule with $k = 0$ accepts
every answer, and the rules with $k > m$ accept none.

Source: introduced here. -/
noncomputable def votesValue (m : ℕ) (T F α β : ℝ) (k : ℕ) : ℝ :=
  α * binomTail m k T - β * binomTail m k F

/-- **The share of the checks that must accept, for many checks.** For real numbers $T$ and $F$,
$s = \log\frac{1 - F}{1 - T} \Big/ \log\frac{T(1 - F)}{F(1 - T)}$. Here $x/0 = 0$, $\log 0 = 0$ and
$\log x = \log |x|$ for $x < 0$. For $0 < F < T < 1$ both logarithms are positive.

Source: introduced here. -/
noncomputable def voteShare (T F : ℝ) : ℝ :=
  Real.log ((1 - F) / (1 - T)) / Real.log (T * (1 - F) / (F * (1 - T)))

/-- **The correction of the number of accepting checks for unequal gain and cost.** For real numbers
$T$, $F$, $\alpha$ and $\beta$, $c = \log(\beta/\alpha) \Big/ \log\frac{T(1 - F)}{F(1 - T)}$; here
$x/0 = 0$, $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$, and $c = 0$ for $\alpha = \beta \ne 0$.

Source: introduced here. -/
noncomputable def voteOffset (T F α β : ℝ) : ℝ :=
  Real.log (β / α) / Real.log (T * (1 - F) / (F * (1 - T)))

/-- **The best number of accepting checks.** For a natural number $m$ and real numbers $T$, $F$,
$\alpha$ and $\beta$, let $D = \log\frac{T(1 - F)}{F(1 - T)}$, $s = \log\frac{1 - F}{1 - T} / D$ and
$c = \log(\beta/\alpha)/D$, with $x/0 = 0$, $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$. The
number is $K = \min(m + 1, \lceil ms + c \rceil_+)$, where $\lceil y \rceil_+$ is the least natural
number at least $y$, which is $0$ for $y \le 0$. So $K$ is the least natural number $k \ge ms + c$
when this number is at most $m + 1$, and $m + 1$ otherwise. The rule that accepts an answer when at
least $K$ of $m$ checks accept it accepts every answer when $K = 0$ and no answer when $K = m + 1$.

Source: introduced here. -/
noncomputable def bestVotes (m : ℕ) (T F α β : ℝ) : ℕ :=
  min (m + 1) ⌈m * voteShare T F + voteOffset T F α β⌉₊

-- The tail of the binomial law as a sum over the sets of accepting checks.
private theorem tail_eq_sum (m k : ℕ) (p : ℝ) :
    binomTail m k p =
      ∑ x : Finset (Fin m), (if k ≤ #x then p ^ #x * (1 - p) ^ (m - #x) else 0) := by
  have h := Finset.sum_powerset_apply_card
    (fun j => if k ≤ j then p ^ j * (1 - p) ^ (m - j) else 0) (x := (univ : Finset (Fin m)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  have hs : Icc k m = (range (m + 1)).filter (fun j => k ≤ j) := by
    ext j
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [binomTail, hs, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [nsmul_eq_mul, mul_assoc]

-- The logarithm of the odds ratio of one check is positive.
private theorem log_odds_pos {T F : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1) :
    0 < Real.log (T * (1 - F) / (F * (1 - T))) := by
  apply Real.log_pos
  rw [one_lt_div (mul_pos hF (by linarith))]
  nlinarith

-- The logarithm of the ratio of the two weighted probabilities of a list of verdicts with `k`
-- acceptances is `D (k - (m s + c))`.
private theorem log_gap {m k : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) (hk : k ≤ m) :
    Real.log (α * (T ^ k * (1 - T) ^ (m - k))) - Real.log (β * (F ^ k * (1 - F) ^ (m - k))) =
      Real.log (T * (1 - F) / (F * (1 - T))) *
        (k - (m * voteShare T F + voteOffset T F α β)) := by
  have hT0 : 0 < T := hF.trans hFT
  have h1T : 0 < 1 - T := by linarith
  have h1F : 0 < 1 - F := by linarith
  have hD := log_odds_pos hF hFT hT
  have key : Real.log (T * (1 - F) / (F * (1 - T))) * (m * voteShare T F + voteOffset T F α β)
      = m * Real.log ((1 - F) / (1 - T)) + Real.log (β / α) := by
    rw [voteShare, voteOffset]
    field_simp
  rw [mul_sub, key, Real.log_mul hα.ne' (by positivity), Real.log_mul hβ.ne' (by positivity),
    Real.log_mul (by positivity) (pow_pos h1T _).ne', Real.log_mul (by positivity)
      (pow_pos h1F _).ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_div h1F.ne' h1T.ne',
    Real.log_div hβ.ne' hα.ne', Real.log_mul hT0.ne' h1F.ne', Real.log_mul hF.ne' h1T.ne',
    Nat.cast_sub hk]
  ring

-- A list of verdicts with `k` acceptances weighs more for a wrong answer exactly when
-- `k < m s + c`.
private theorem sign_lt {m k : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) (hk : k ≤ m) :
    α * (T ^ k * (1 - T) ^ (m - k)) < β * (F ^ k * (1 - F) ^ (m - k)) ↔
      (k : ℝ) < m * voteShare T F + voteOffset T F α β := by
  have hT0 : 0 < T := hF.trans hFT
  have h1T : 0 < 1 - T := by linarith
  have h1F : 0 < 1 - F := by linarith
  have hD := log_odds_pos hF hFT hT
  have hl := log_gap (m := m) (k := k) hF hFT hT hα hβ hk
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    nlinarith [mul_nonneg hD.le (show (0 : ℝ) ≤ k - (m * voteShare T F + voteOffset T F α β) by
      linarith)]
  · intro h
    nlinarith [mul_pos hD (show (0 : ℝ) < m * voteShare T F + voteOffset T F α β - k by
      linarith)]

-- The two weights are equal exactly when `k = m s + c`.
private theorem sign_eq {m k : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) (hk : k ≤ m) :
    α * (T ^ k * (1 - T) ^ (m - k)) = β * (F ^ k * (1 - F) ^ (m - k)) ↔
      (k : ℝ) = m * voteShare T F + voteOffset T F α β := by
  have hT0 : 0 < T := hF.trans hFT
  have h1T : 0 < 1 - T := by linarith
  have h1F : 0 < 1 - F := by linarith
  have hD := log_odds_pos hF hFT hT
  have hl := log_gap (m := m) (k := k) hF hFT hT hα hβ hk
  rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (by positivity))]
  constructor
  · intro h
    have h0 : Real.log (T * (1 - F) / (F * (1 - T))) *
        (k - (m * voteShare T F + voteOffset T F α β)) = 0 := by
      rw [← hl, h]
      ring
    have := (mul_eq_zero.1 h0).resolve_left hD.ne'
    linarith
  · intro h
    have h0 : Real.log (α * (T ^ k * (1 - T) ^ (m - k))) -
        Real.log (β * (F ^ k * (1 - F) ^ (m - k))) = 0 := by
      rw [hl, h]
      ring
    linarith

-- A sequence that does not decrease from one index to the next does not decrease.
private theorem chain_le (f : ℕ → ℝ) {a b : ℕ} (h : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1))
    (hab : a ≤ b) : f a ≤ f b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => simp
  | succ n ih =>
    exact (ih (fun j h1 h2 => h j h1 (by omega)) (by omega)).trans (h _ (by omega) (by omega))

/-- **The rule that accepts an answer when at least $k$ of $m$ independent checks accept it has the
value $U_k$, and one more vote changes it by
$U_{k+1} - U_k = -\binom{m}{k}\bigl(\alpha T^k (1 - T)^{m-k} - \beta F^k (1 - F)^{m-k}\bigr)$.** Let
$m$ be a natural number and $T$, $F$, $\alpha$, $\beta$ real numbers. Describe the verdicts of $m$
checks by the set $x \subseteq \{1, \dots, m\}$ of the checks that accept, and give $x$ the weights
$T^{|x|} (1 - T)^{m-|x|}$ and $F^{|x|} (1 - F)^{m-|x|}$: for $0 \le F, T \le 1$ these are its
probabilities for a right and for a wrong answer when the checks are independent and accept a right
answer with probability $T$ and a wrong one with probability $F$. For a real number $p$ write
$P_p(k) = \sum_{j=k}^{m} \binom{m}{j} p^j (1 - p)^{m-j}$, and let
$U_k = \alpha P_T(k) - \beta P_F(k)$. Then:

1. for every natural number $k$, $U_k = \alpha\, W_T(k) - \beta\, W_F(k)$, where
   $W_p(k) = \sum_{|x| \ge k} p^{|x|} (1 - p)^{m-|x|}$: $U_k$ is the value of the rule that accepts
   an answer when at least $k$ checks accept it;
2. $U_0 = \alpha - \beta$: accepting every answer has the value $\alpha - \beta$;
3. $U_{m+1} = 0$: accepting no answer has the value $0$;
4. for $k \le m$,
   $U_k - U_{k+1} = \binom{m}{k} \bigl(\alpha T^k (1 - T)^{m-k} - \beta F^k (1 - F)^{m-k}\bigr)$.

Source: derived here. -/
theorem value_of_votes (m : ℕ) (T F α β : ℝ) :
    (∀ k, votesValue m T F α β k =
      α * ∑ x : Finset (Fin m), (if k ≤ #x then T ^ #x * (1 - T) ^ (m - #x) else 0) -
        β * ∑ x : Finset (Fin m), (if k ≤ #x then F ^ #x * (1 - F) ^ (m - #x) else 0)) ∧
    votesValue m T F α β 0 = α - β ∧ votesValue m T F α β (m + 1) = 0 ∧
    ∀ {k}, k ≤ m → votesValue m T F α β k - votesValue m T F α β (k + 1) =
      (m.choose k : ℝ) * (α * T ^ k * (1 - T) ^ (m - k) - β * F ^ k * (1 - F) ^ (m - k)) := by
  refine ⟨fun k => by rw [votesValue, tail_eq_sum, tail_eq_sum], ?_, ?_, fun {k} hk => ?_⟩
  · rw [votesValue, binomTail_zero, binomTail_zero]
    ring
  · rw [votesValue, binomTail_of_lt (Nat.lt_succ_self m), binomTail_of_lt (Nat.lt_succ_self m)]
    ring
  · rw [votesValue, votesValue, binomTail_eq_mass_add_of_le hk T, binomTail_eq_mass_add_of_le hk F]
    ring

/-- **For $0 < F < T < 1$ and $\alpha, \beta > 0$, with $D = \log\frac{T(1 - F)}{F(1 - T)}$, $s =
\log\frac{1 - F}{1 - T} / D$ and $c = \log(\beta/\alpha)/D$, the least natural number $k \ge ms +
c$, cut at $m + 1$, is a best number of accepting checks out of $m$, and no other rule, even a
randomized one, is better.** Let $m$ be a natural number, $0 < F < T < 1$ and $\alpha, \beta > 0$. A
verifier accepts a right answer with probability $T$ and a wrong one with probability $F$, and an
answer is checked $m$ times independently; $\alpha$ is the gain of an accepted right answer times
the share of right answers and $\beta$ is the cost of an accepted wrong answer times the share of
wrong ones. Describe the verdicts by the set $x \subseteq \{1, \dots, m\}$ of the checks that
accept; it has the probability $T^{|x|} (1 - T)^{m-|x|}$ for a right answer and $F^{|x|} (1 -
F)^{m-|x|}$ for a wrong one. For $k = 0, \dots, m + 1$, the rule that accepts an answer when at
least $k$ checks accept it has the value $U_k = \alpha P_T(k) - \beta P_F(k)$, the expected gain per
answer, where $P_p(k) = \sum_{j=k}^{m} \binom{m}{j} p^j (1 - p)^{m-j}$. Let $D = \log\frac{T(1 -
F)}{F(1 - T)}$, which is positive, $s = \log\frac{1 - F}{1 - T} / D$, $c = \log(\beta/\alpha)/D$ and
$K = \min(m + 1, \lceil ms + c \rceil_+)$, where $\lceil y \rceil_+$ is the least natural number at
least $y$ ($0$ for $y \le 0$). Then:

1. for $k \le m$, $U_{k+1} > U_k$ exactly when $k < ms + c$;
2. for $k \le m$, $U_{k+1} = U_k$ exactly when $k = ms + c$;
3. $U_k \le U_K$ for every $k \le m + 1$: the best rule accepts an answer when at least $K$ checks
   accept it;
4. if $U_k = U_K$ for some $k \le m + 1$, then $k = K$, or $k = K + 1$ and $K = ms + c$;
5. for every function $\varphi$ from the subsets of $\{1, \dots, m\}$ to $[0, 1]$,
   $\alpha\, \Phi_T - \beta\, \Phi_F \le U_K$, where
   $\Phi_p = \sum_x \varphi(x)\, p^{|x|} (1 - p)^{m-|x|}$, the sum over all subsets $x$: no rule
   that accepts an answer with a probability $\varphi(x)$ that depends on which checks accept, not
   only on their number, has a larger value.

So $U$ increases strictly up to $K$ and decreases from there, strictly except for one possible tie.

Source: item 5 is the weighted form of the lemma of J. Neyman and E. S. Pearson, *On the problem of
the most efficient tests of statistical hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933),
289–337 (not read; unverified), for the two laws of the verdicts. Derived here: items 1 to 4, with
their proofs. -/
theorem best_number_of_votes {m : ℕ} {T F α β : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ k ≤ m, (votesValue m T F α β k < votesValue m T F α β (k + 1) ↔
      (k : ℝ) < m * voteShare T F + voteOffset T F α β)) ∧
    (∀ k ≤ m, (votesValue m T F α β (k + 1) = votesValue m T F α β k ↔
      (k : ℝ) = m * voteShare T F + voteOffset T F α β)) ∧
    (∀ k ≤ m + 1, votesValue m T F α β k ≤ votesValue m T F α β (bestVotes m T F α β)) ∧
    (∀ k ≤ m + 1, votesValue m T F α β k = votesValue m T F α β (bestVotes m T F α β) →
      k = bestVotes m T F α β ∨ (k = bestVotes m T F α β + 1 ∧
        (bestVotes m T F α β : ℝ) = m * voteShare T F + voteOffset T F α β)) ∧
    ∀ φ : Finset (Fin m) → ℝ, (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      α * ∑ x, φ x * (T ^ #x * (1 - T) ^ (m - #x)) -
          β * ∑ x, φ x * (F ^ #x * (1 - F) ^ (m - #x)) ≤
        votesValue m T F α β (bestVotes m T F α β) := by
  set U := votesValue m T F α β with hU
  set y := (m : ℝ) * voteShare T F + voteOffset T F α β with hy
  set K := bestVotes m T F α β with hK
  have hKdef : K = min (m + 1) ⌈y⌉₊ := rfl
  have hdiff : ∀ k ≤ m, U k - U (k + 1) = (m.choose k : ℝ) *
      (α * (T ^ k * (1 - T) ^ (m - k)) - β * (F ^ k * (1 - F) ^ (m - k))) := by
    intro k hk
    rw [(value_of_votes m T F α β).2.2.2 hk]
    ring
  have hC : ∀ k ≤ m, (0 : ℝ) < m.choose k := fun k hk => by exact_mod_cast Nat.choose_pos hk
  have h1 : ∀ k ≤ m, (U k < U (k + 1) ↔ (k : ℝ) < y) := by
    intro k hk
    rw [← sign_lt hF hFT hT hα hβ hk]
    have := hdiff k hk
    have := hC k hk
    constructor
    · intro h
      by_contra h'
      rw [not_lt] at h'
      nlinarith [mul_nonneg this.le (show (0 : ℝ) ≤ α * (T ^ k * (1 - T) ^ (m - k)) -
        β * (F ^ k * (1 - F) ^ (m - k)) by linarith)]
    · intro h
      nlinarith [mul_pos this (show (0 : ℝ) < β * (F ^ k * (1 - F) ^ (m - k)) -
        α * (T ^ k * (1 - T) ^ (m - k)) by linarith)]
  have h2 : ∀ k ≤ m, (U (k + 1) = U k ↔ (k : ℝ) = y) := by
    intro k hk
    rw [← sign_eq hF hFT hT hα hβ hk]
    have hd := hdiff k hk
    have hc := (hC k hk).ne'
    constructor
    · intro h
      have h0 : (m.choose k : ℝ) * (α * (T ^ k * (1 - T) ^ (m - k)) -
          β * (F ^ k * (1 - F) ^ (m - k))) = 0 := by
        rw [← hd, h]
        ring
      have := (mul_eq_zero.1 h0).resolve_left hc
      linarith
    · intro h
      rw [h] at hd
      have : U k - U (k + 1) = 0 := by rw [hd]; ring
      linarith
  have hKm : K ≤ m + 1 := by rw [hKdef]; exact min_le_left _ _
  have up : ∀ j, j < K → U j < U (j + 1) := by
    intro j hj
    have hj' : j < ⌈y⌉₊ := lt_of_lt_of_le hj (by rw [hKdef]; exact min_le_right _ _)
    exact (h1 j (by omega)).2 (Nat.lt_ceil.1 hj')
  have hyK : ∀ j, K ≤ j → j ≤ m → y ≤ j := by
    intro j hj hjm
    have : ⌈y⌉₊ ≤ j := by
      rw [hKdef] at hj
      rcases min_le_iff.1 hj with h | h
      · omega
      · exact h
    exact (Nat.le_ceil y).trans (by exact_mod_cast this)
  have down : ∀ j, K ≤ j → j ≤ m → U (j + 1) ≤ U j := by
    intro j hj hjm
    exact not_lt.1 fun h => absurd ((h1 j hjm).1 h) (not_lt.2 (hyK j hj hjm))
  have down' : ∀ j, K + 1 ≤ j → j ≤ m → U (j + 1) < U j := by
    intro j hj hjm
    refine lt_of_le_of_ne (down j (by omega) hjm) fun h => ?_
    have h3 := (h2 j hjm).1 h
    have h4 := hyK K le_rfl (by omega)
    have : (K : ℝ) + 1 ≤ j := by exact_mod_cast hj
    linarith
  have upto : ∀ k ≤ K, U k ≤ U K := fun k hk =>
    chain_le U (fun j _ hj => (up j hj).le) hk
  have from_ : ∀ a b, K ≤ a → a ≤ b → b ≤ m + 1 → U b ≤ U a := by
    intro a b ha hab hb
    have := chain_le (fun j => -U j) (a := a) (b := b)
      (fun j hj hjb => by simp only [neg_le_neg_iff]; exact down j (by omega) (by omega)) hab
    simpa using this
  have h3 : ∀ k ≤ m + 1, U k ≤ U K := by
    intro k hk
    rcases le_total k K with h | h
    · exact upto k h
    · exact from_ K k le_rfl h hk
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro k hk hUk
    rcases lt_or_ge k K with h | h
    · have := (up k h).trans_le (upto (k + 1) h)
      linarith
    rcases eq_or_lt_of_le h with h' | h'
    · exact Or.inl h'.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h') with h'' | h''
    · refine Or.inr ⟨h''.symm, ?_⟩
      have hKm' : K ≤ m := by omega
      have : U (K + 1) = U K := by rw [show K + 1 = k from h'']; exact hUk
      exact (h2 K hKm').1 this
    · have e1 := from_ (K + 2) k (by omega) h'' hk
      have e2 := down' (K + 1) le_rfl (by omega)
      have e3 := down K le_rfl (by omega)
      linarith
  · intro φ h0 h1'
    have hT0 : 0 < T := hF.trans hFT
    rw [hU, (value_of_votes m T F α β).1 K, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have hx : #x ≤ m := by simpa using card_le_univ x
    have hs := sign_lt hF hFT hT hα hβ hx (m := m)
    have hφ0 := h0 x
    have hφ1 := h1' x
    split_ifs with hKx
    · have : ¬ ((#x : ℕ) : ℝ) < y := not_lt.2 (hyK _ hKx hx)
      have hd : β * (F ^ #x * (1 - F) ^ (m - #x)) ≤ α * (T ^ #x * (1 - T) ^ (m - #x)) :=
        not_lt.1 fun h => this (hs.1 h)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - φ x by linarith)
        (show (0 : ℝ) ≤ α * (T ^ #x * (1 - T) ^ (m - #x)) - β * (F ^ #x * (1 - F) ^ (m - #x))
          by linarith)]
    · have hlt : #x < ⌈y⌉₊ := by
        rw [hKdef, not_le, lt_min_iff] at hKx
        exact hKx.2
      have hd := hs.2 (Nat.lt_ceil.1 hlt)
      nlinarith [mul_nonneg hφ0 (show (0 : ℝ) ≤ β * (F ^ #x * (1 - F) ^ (m - #x)) -
        α * (T ^ #x * (1 - T) ^ (m - #x)) by linarith)]


-- The share in terms of the logarithms `a` and `b` of the two likelihood ratios of one check,
-- and the bounds that make `F < s < T`.
private theorem share_facts {T F : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1) :
    0 < Real.log (T / F) ∧ 0 < Real.log ((1 - F) / (1 - T)) ∧
    voteShare T F = Real.log ((1 - F) / (1 - T)) /
      (Real.log (T / F) + Real.log ((1 - F) / (1 - T))) ∧
    F * Real.log (T / F) < T - F ∧ T - F < T * Real.log (T / F) ∧
    (1 - T) * Real.log ((1 - F) / (1 - T)) < T - F ∧
    T - F < (1 - F) * Real.log ((1 - F) / (1 - T)) := by
  have hT0 : 0 < T := hF.trans hFT
  have h1T : 0 < 1 - T := by linarith
  have h1F : 0 < 1 - F := by linarith
  have ha : 0 < Real.log (T / F) := Real.log_pos (by rw [one_lt_div hF]; exact hFT)
  have hb : 0 < Real.log ((1 - F) / (1 - T)) :=
    Real.log_pos (by rw [one_lt_div h1T]; linarith)
  have hne1 : T / F ≠ 1 := fun h => hFT.ne' ((div_eq_one_iff_eq hF.ne').1 h)
  have hne2 : F / T ≠ 1 := fun h => hFT.ne ((div_eq_one_iff_eq hT0.ne').1 h)
  have hne3 : (1 - F) / (1 - T) ≠ 1 := fun h => by
    have := (div_eq_one_iff_eq h1T.ne').1 h
    linarith
  have hne4 : (1 - T) / (1 - F) ≠ 1 := fun h => by
    have := (div_eq_one_iff_eq h1F.ne').1 h
    linarith
  have e1 := Real.log_lt_sub_one_of_pos (div_pos hT0 hF) hne1
  have e2 := Real.log_lt_sub_one_of_pos (div_pos hF hT0) hne2
  have e3 := Real.log_lt_sub_one_of_pos (div_pos h1F h1T) hne3
  have e4 := Real.log_lt_sub_one_of_pos (div_pos h1T h1F) hne4
  have r2 : Real.log (F / T) = -Real.log (T / F) := by
    rw [Real.log_div hF.ne' hT0.ne', Real.log_div hT0.ne' hF.ne']
    ring
  have r4 : Real.log ((1 - T) / (1 - F)) = -Real.log ((1 - F) / (1 - T)) := by
    rw [Real.log_div h1T.ne' h1F.ne', Real.log_div h1F.ne' h1T.ne']
    ring
  have m1 : F * (T / F - 1) = T - F := by field_simp
  have m2 : T * (F / T - 1) = F - T := by field_simp
  have m3 : (1 - T) * ((1 - F) / (1 - T) - 1) = T - F := by field_simp; ring
  have m4 : (1 - F) * ((1 - T) / (1 - F) - 1) = F - T := by field_simp; ring
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [voteShare, mul_div_mul_comm, Real.log_mul (div_pos hT0 hF).ne' (div_pos h1F h1T).ne']
  · nlinarith [mul_lt_mul_of_pos_left e1 hF]
  · nlinarith [mul_lt_mul_of_pos_left e2 hT0]
  · nlinarith [mul_lt_mul_of_pos_left e3 h1T]
  · nlinarith [mul_lt_mul_of_pos_left e4 h1F]

-- The strict majority of `m` votes, `⌊m/2⌋ + 1`, is about half of them.
private theorem tendsto_majority :
    Tendsto (fun m : ℕ => ((m / 2 + 1 : ℕ) : ℝ) / m) atTop (𝓝 (1 / 2)) := by
  have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) + 1 / m) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hm']
    have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      exact_mod_cast this
    push_cast
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by
      have : 2 * (m / 2) ≤ m := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hm']
    push_cast
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    linarith

/-- **For $0 < F < T < 1$ the share $s = \log\frac{1 - F}{1 - T} \Big/ \log\frac{T(1 - F)}{F(1 -
T)}$ lies strictly between $F$ and $T$, equals $1/2$ exactly when $T + F = 1$, and is the limit of
the least best number of accepting checks out of $m$ divided by $m$, for any $\alpha, \beta > 0$.**
Let $0 < F < T < 1$, $D = \log\frac{T(1 - F)}{F(1 - T)}$ and $s = \log\frac{1 - F}{1 - T} / D$.
Then:

1. $F < s$;
2. $s < T$;
3. $s = 1/2$ exactly when $T + F = 1$;
4. $s > 1/2$ exactly when $T + F > 1$;
5. for all $\alpha, \beta > 0$, with $c = \log(\beta/\alpha)/D$ and
   $K_m = \min(m + 1, \lceil ms + c \rceil_+)$ for every natural number $m$, where
   $\lceil y \rceil_+$ is the least natural number at least $y$ ($0$ for $y \le 0$): $K_m/m$ tends
   to $s$ as $m$ tends to infinity; if $T + F > 1$, then $\lfloor m/2 \rfloor + 1 < K_m$ for all
   large $m$; and if $T + F < 1$, then $K_m < \lfloor m/2 \rfloor + 1$ for all large $m$.

The strict majority of $m$ votes is $\lfloor m/2 \rfloor + 1$, and its share tends to $1/2$. So for
$T + F \ne 1$ the best number of votes $K_m$ is not the majority for any large $m$: it is larger for
an indulgent verifier ($T + F > 1$) and smaller for a severe one ($T + F < 1$).

Source: derived here. -/
theorem vote_share_between {T F : ℝ} (hF : 0 < F) (hFT : F < T) (hT : T < 1) :
    F < voteShare T F ∧ voteShare T F < T ∧ (voteShare T F = 1 / 2 ↔ T + F = 1) ∧
    (1 / 2 < voteShare T F ↔ 1 < T + F) ∧
    ∀ {α β : ℝ}, 0 < α → 0 < β →
      Tendsto (fun m : ℕ => (bestVotes m T F α β : ℝ) / m) atTop (𝓝 (voteShare T F)) ∧
      (1 < T + F → ∀ᶠ m in atTop, m / 2 + 1 < bestVotes m T F α β) ∧
      (T + F < 1 → ∀ᶠ m in atTop, bestVotes m T F α β < m / 2 + 1) := by
  have hT0 : 0 < T := hF.trans hFT
  have h1T : 0 < 1 - T := by linarith
  have h1F : 0 < 1 - F := by linarith
  obtain ⟨ha, hb, hs, e1, e2, e3, e4⟩ := share_facts hF hFT hT
  set a := Real.log (T / F)
  set b := Real.log ((1 - F) / (1 - T))
  have hab : 0 < a + b := by linarith
  have hlow : F < voteShare T F := by
    rw [hs, lt_div_iff₀ hab]
    nlinarith
  have hup : voteShare T F < T := by
    rw [hs, div_lt_iff₀ hab]
    nlinarith
  have hratio : T / F = (1 - F) / (1 - T) ↔ T + F = 1 := by
    rw [div_eq_div_iff hF.ne' h1T.ne']
    constructor
    · intro h
      have h0 : (T - F) * (1 - T - F) = 0 := by linear_combination h
      have := (mul_eq_zero.1 h0).resolve_left (by linarith)
      linarith
    · intro h
      have : F = 1 - T := by linarith
      rw [this]
      ring
  have hhalf : voteShare T F = 1 / 2 ↔ T + F = 1 := by
    rw [← hratio, ← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.2 (div_pos hT0 hF))
      (Set.mem_Ioi.2 (div_pos h1F h1T)), hs, div_eq_iff hab.ne']
    constructor <;> intro h <;> linarith
  have hmore : 1 / 2 < voteShare T F ↔ 1 < T + F := by
    have : T / F < (1 - F) / (1 - T) ↔ 1 < T + F := by
      rw [div_lt_div_iff₀ hF h1T]
      constructor
      · intro h
        by_contra h'
        rw [not_lt] at h'
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - F by linarith)
          (show (0 : ℝ) ≤ 1 - T - F by linarith)]
      · intro h
        nlinarith [mul_pos (show (0 : ℝ) < T - F by linarith)
          (show (0 : ℝ) < T + F - 1 by linarith)]
    rw [← this, ← Real.log_lt_log_iff (div_pos hT0 hF) (div_pos h1F h1T), hs,
      lt_div_iff₀ hab]
    constructor <;> intro h <;> linarith
  refine ⟨hlow, hup, hhalf, hmore, fun {α β} hα hβ => ?_⟩
  set s := voteShare T F with hsdef
  set c := voteOffset T F α β
  have hs0 : 0 < s := hF.trans hlow
  have hs1 : s < 1 := hup.trans hT
  obtain ⟨N1, hN1⟩ := exists_nat_gt (-c / s)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((c - 1) / (1 - s))
  have hev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ m ∧ 0 ≤ m * s + c ∧ m * s + c ≤ m + 1 := by
    filter_upwards [eventually_ge_atTop (max N1 N2 + 1)] with m hm
    have hm1 : (N1 : ℝ) ≤ m := by exact_mod_cast (le_max_left N1 N2).trans (by omega)
    have hm2 : (N2 : ℝ) ≤ m := by exact_mod_cast (le_max_right N1 N2).trans (by omega)
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : -c / s < m := hN1.trans_le hm1
    have h2 : (c - 1) / (1 - s) < m := hN2.trans_le hm2
    rw [div_lt_iff₀ hs0] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    refine ⟨hm0, by linarith, by nlinarith⟩
  have hlim : Tendsto (fun m : ℕ => (bestVotes m T F α β : ℝ) / m) atTop (𝓝 s) := by
    have g1 : Tendsto (fun m : ℕ => s + c / m) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
    have g2 : Tendsto (fun m : ℕ => s + (c + 1) / m) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (c + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g1 g2 ?_ ?_
    · filter_upwards [hev] with m ⟨hm0, _, hle⟩
      have hm' : (0 : ℝ) < m := by linarith
      have hK : (m : ℝ) * s + c ≤ bestVotes m T F α β := by
        rw [bestVotes, Nat.cast_min]
        push_cast
        exact le_min hle (Nat.le_ceil _)
      rw [show s + c / m = (m * s + c) / m by field_simp]
      exact div_le_div_of_nonneg_right hK hm'.le
    · filter_upwards [hev] with m ⟨hm0, hpos, _⟩
      have hm' : (0 : ℝ) < m := by linarith
      have hK : (bestVotes m T F α β : ℝ) ≤ m * s + c + 1 := by
        have h1 : bestVotes m T F α β ≤ ⌈(m : ℝ) * s + c⌉₊ := min_le_right _ _
        have h2 := Nat.ceil_lt_add_one hpos
        have h3 : (bestVotes m T F α β : ℝ) ≤ ⌈(m : ℝ) * s + c⌉₊ := by exact_mod_cast h1
        linarith
      rw [show s + (c + 1) / m = (m * s + c + 1) / m by field_simp; ring]
      exact div_le_div_of_nonneg_right hK hm'.le
  refine ⟨hlim, fun h => ?_, fun h => ?_⟩
  · have hd := (hlim.sub tendsto_majority).eventually_const_lt
      (show (0 : ℝ) < s - 1 / 2 by linarith [hmore.2 h])
    filter_upwards [hd, eventually_ge_atTop 1] with m hm hm1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    have : ((m / 2 + 1 : ℕ) : ℝ) / m < (bestVotes m T F α β : ℝ) / m := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hm').1 this
  · have hlt : s < 1 / 2 := by
      rcases lt_trichotomy s (1 / 2) with h' | h' | h'
      · exact h'
      · linarith [hhalf.1 h']
      · linarith [hmore.1 h']
    have hd := (hlim.sub tendsto_majority).eventually_lt_const
      (show s - 1 / 2 < 0 by linarith)
    filter_upwards [hd, eventually_ge_atTop 1] with m hm hm1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    have : (bestVotes m T F α β : ℝ) / m < ((m / 2 + 1 : ℕ) : ℝ) / m := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hm').1 this

end MathlibExt.Probability.Statistics.BestNumberOfVotes
