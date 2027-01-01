/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An arm that pays rarely

A rare arm pays $1/\varepsilon$ with probability $\varepsilon$ and $0$ otherwise, so its mean is
$1$, against $1/2$ for a sure arm. Until the rare arm pays, a policy cannot tell it from an arm that
never pays. How much must every policy lose over $T$ rounds, and what does an optimistic index lose?
In bandit A the rare arm pays $1/\varepsilon$ with probability $\varepsilon$ and $0$ otherwise; in
bandit B it pays $0$; the sure arm pays $1/2$ in both. Each play of the sure arm in A and each play
of the rare arm in B loses $1/2$, so the regrets are $R_A = S/2$ and $R_B = N/2$, with $S$ the
expected number of plays of the sure arm in A and $N$ the number of plays of the rare arm in B.

* `sureCount`, `rareCount`, `regretSum`, `commitRule`, `ucb`: for a deterministic policy that maps
  histories to arms, the expected number $S$ of plays of the sure arm in A and the number $N$ of
  plays of the rare arm in B; the sum $R_A + R_B = (S + N)/2$; the rule that plays the rare arm $m$
  times or until its first reward, and for good after a reward; and the index policy with bonus
  $(1/\varepsilon)\sqrt{2 \ln t / n}$.
* `le_sureCount`: for $0 \le \varepsilon \le 1$, a policy that plays the rare arm $m$ times in B
  plays the sure arm at least $(T - m)(1 - \varepsilon)^m$ times in expectation in A.
* `isLeast_regretSum`: for $0 \le \varepsilon \le 1$, the least value of $R_A + R_B$ over
  deterministic policies is $\frac12 \min_{0 \le m \le T} [m + (T - m)(1 - \varepsilon)^m]$; the
  rule with $m$ attains $\frac12 [m + (T - m)(1 - \varepsilon)^m]$; and no mixture of finitely many
  deterministic policies does better.
* `regretSum_bounds`: for $0 < \varepsilon < 1$, $T \ge 1$ and $c = \ln(1/(1 - \varepsilon))$, every
  $m \le T$ has $m + (T - m)(1 - \varepsilon)^m \ge \min(T/2, (1 + \ln(cT/2))/c)$, and if $cT \ge 1$
  some $m \le T$ has $m + (T - m)(1 - \varepsilon)^m \le \ln(cT)/c + 1 + 1/c$.
* `le_rareCount_ucb`: for $\varepsilon > 0$ and $T \ge 4$, the index policy plays the rare arm at
  least $\min(T/2, 2 \ln(T/2) / (\varepsilon/2 + \sqrt{2 \ln T / (T/2 - 1)})^2)$ times in $T$ rounds
  of B.

**Reading.** The sum $R_A + R_B$ is what every policy must lose in the two bandits together, since
it sees the same history in both until the rare arm pays. For $0 < \varepsilon < 1$, $T \ge 1$ and
$cT \ge 1$, the least sum lies between $\frac12 \min(T/2, (1 + \ln(cT/2))/c)$ and
$\frac12 (\ln(cT)/c + 1 + 1/c)$. For $\varepsilon > 0$ and $T \ge 4$, the index policy, whose bonus
is scaled to the range $1/\varepsilon$ of the rare arm, has $R_B$ at least half of
$\min(T/2, 2 \ln(T/2) / (\varepsilon/2 + \sqrt{2 \ln T / (T/2 - 1)})^2)$. Nothing is stated about
the regret of the index policy in A, about other bonuses, or about randomized policies other than
mixtures of deterministic ones.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
  Machine Learning 47 (2002).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.RarePayingArm

open Finset Real

/-- **Expected number of plays of the sure arm in bandit A.** For a real number $\varepsilon$, a
deterministic policy $\pi$ that maps a history (a list of rounds (arm, reward), newest first, with
arm true for the rare arm) to an arm, a number $n$ of rounds and a history $h$: with no round left
the number is $0$; with $n + 1$ rounds left, if $\pi(h)$ is the rare arm the history grows by (rare,
$1/\varepsilon$) with weight $\varepsilon$ and by (rare, $0$) with weight $1 - \varepsilon$, and if
$\pi(h)$ is the sure arm the number grows by $1$ and the history by (sure, $1/2$). For
$0 < \varepsilon \le 1$ it stands for the expected number of plays of the sure arm in the next $n$
rounds of bandit A, where the rare arm pays $1/\varepsilon$ with probability $\varepsilon$ and $0$
otherwise and the sure arm pays $1/2$.

Source: introduced here as notation. -/
noncomputable def sureCount (ε : ℝ) (π : List (Bool × ℝ) → Bool) : ℕ → List (Bool × ℝ) → ℝ
  | 0, _ => 0
  | n + 1, h => if π h then
      ε * sureCount ε π n ((true, 1 / ε) :: h) + (1 - ε) * sureCount ε π n ((true, 0) :: h)
    else 1 + sureCount ε π n ((false, 1 / 2) :: h)

/-- **Number of plays of the rare arm in bandit B.** For a deterministic policy $\pi$, a number $n$
of rounds and a history $h$: with no round left the number is $0$; with $n + 1$ rounds left, if
$\pi(h)$ is the rare arm the number grows by $1$ and the history by (rare, $0$), and otherwise the
history grows by (sure, $1/2$). It is the number of plays of the rare arm in the next $n$ rounds of
bandit B, where the rare arm pays $0$ and the sure arm pays $1/2$.

Source: introduced here as notation. -/
noncomputable def rareCount (π : List (Bool × ℝ) → Bool) : ℕ → List (Bool × ℝ) → ℕ
  | 0, _ => 0
  | n + 1, h => if π h then rareCount π n ((true, 0) :: h) + 1
    else rareCount π n ((false, 1 / 2) :: h)

/-- **Sum of the regrets in the two bandits.** For a real number $\varepsilon$, a deterministic
policy $\pi$ and a number $T$ of rounds, $(S + N)/2$, where $S$ is the expected number of plays of
the sure arm in $T$ rounds of A and $N$ the number of plays of the rare arm in $T$ rounds of B, both
from the empty history. For $0 < \varepsilon \le 1$ the better arm is the rare arm in A (mean $1$)
and the sure arm in B (mean $1/2$), and each play of the other arm loses $1/2$, so it stands for
$R_A + R_B$.

Source: introduced here as notation. -/
noncomputable def regretSum (ε : ℝ) (π : List (Bool × ℝ) → Bool) (T : ℕ) : ℝ :=
  (sureCount ε π T [] + rareCount π T []) / 2

/-- **Commit after $m$ plays of the rare arm.** For a number $m$ and a history $h$, the rare arm if
the rare arm has given a nonzero reward in $h$ or has been played fewer than $m$ times in $h$, and
the sure arm otherwise.

Source: introduced here as notation. -/
noncomputable def commitRule (m : ℕ) (h : List (Bool × ℝ)) : Bool :=
  decide ((∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0) ∨ h.countP (fun r => r.1) < m)

/-- **An optimistic index policy.** For a real number $\varepsilon$ and a history $h$ with $r$ plays
of the rare arm and $s$ plays of the sure arm, $t = r + s$ plays in all: the rare arm if $r = 0$;
the sure arm if $r \ge 1$ and $s = 0$; otherwise the rare arm exactly when
$\mu_s + (1/\varepsilon)\sqrt{2 \ln t / s} \le \mu_r + (1/\varepsilon)\sqrt{2 \ln t / r}$, where
$\mu_r$ and $\mu_s$ are the mean rewards of the two arms in $h$. Ties go to the rare arm.

Source: the index of UCB1, in substance, from P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time
analysis of the multiarmed bandit problem*, Machine Learning 47 (2002), scaled here to the range
$[0, 1/\varepsilon]$ of the rewards of the rare arm. -/
noncomputable def ucb (ε : ℝ) (h : List (Bool × ℝ)) : Bool :=
  let r := h.countP fun x => x.1
  let s := h.countP fun x => !x.1
  let t : ℝ := h.length
  if r = 0 then true else if s = 0 then false else
    decide (((h.filter fun x => !x.1).map Prod.snd).sum / s + 1 / ε * √(2 * log t / s) ≤
      ((h.filter fun x => x.1).map Prod.snd).sum / r + 1 / ε * √(2 * log t / r))

section Proofs

variable {ε : ℝ} (π : List (Bool × ℝ) → Bool)

-- the expected count is nonnegative
private lemma sureCount_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ n h, 0 ≤ sureCount ε π n h
  | 0, _ => le_rfl
  | n + 1, h => by
    have a := sureCount_nonneg h0 h1 n
    simp only [sureCount]
    split_ifs
    · exact add_nonneg (mul_nonneg h0 (a _)) (mul_nonneg (by linarith) (a _))
    · linarith [a ((false, 1 / 2) :: h)]

-- at most one play per round
omit ε in
private lemma rareCount_le : ∀ n h, rareCount π n h ≤ n
  | 0, _ => le_rfl
  | n + 1, h => by
    have a := rareCount_le n
    simp only [rareCount]
    split_ifs
    · have := a ((true, 0) :: h)
      omega
    · have := a ((false, 1 / 2) :: h)
      omega

-- the sure plays in A on the event that the rare arm pays nothing
private lemma le_sureCount_aux (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ (n : ℕ) h, ((n : ℝ) - rareCount π n h) * (1 - ε) ^ rareCount π n h ≤ sureCount ε π n h
  | 0, _ => by simp [rareCount, sureCount]
  | n + 1, h => by
    have ih := le_sureCount_aux h0 h1 n
    simp only [rareCount, sureCount]
    split_ifs
    · have hX := sureCount_nonneg π h0 h1 n ((true, 1 / ε) :: h)
      have hY := ih ((true, 0) :: h)
      have h1e : 0 ≤ 1 - ε := by linarith
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hY h1e, mul_nonneg h0 hX]
    · have hY := ih ((false, 1 / 2) :: h)
      have hp : (1 - ε) ^ rareCount π n ((false, 1 / 2) :: h) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      push_cast
      nlinarith

-- a zero reward of the rare arm adds no nonzero reward
omit ε in
private lemma seen_cons_zero (h : List (Bool × ℝ)) :
    (∃ r ∈ (true, (0 : ℝ)) :: h, r.1 = true ∧ r.2 ≠ 0) ↔ ∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0 := by
  simp

-- a play of the sure arm adds no reward of the rare arm
omit ε in
private lemma seen_cons_sure (h : List (Bool × ℝ)) :
    (∃ r ∈ (false, (1 / 2 : ℝ)) :: h, r.1 = true ∧ r.2 ≠ 0) ↔
      ∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0 := by
  simp

-- the rule plays the rare arm until it has played it `m` times, in B
omit ε in
private lemma rareCount_commitRule (m : ℕ) :
    ∀ n h, ¬ (∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0) →
      rareCount (commitRule m) n h = min n (m - h.countP fun r => r.1)
  | 0, _, _ => by simp [rareCount]
  | n + 1, h, hR => by
    simp only [rareCount, commitRule, hR, false_or, decide_eq_true_eq]
    split_ifs with hk
    · rw [rareCount_commitRule m n _ (by rwa [seen_cons_zero])]
      simp only [List.countP_cons, ↓reduceIte]
      omega
    · rw [rareCount_commitRule m n _ (by rwa [seen_cons_sure])]
      simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega

-- after a reward the rule plays the rare arm for good
private lemma sureCount_commitRule_seen (m : ℕ) :
    ∀ n h, (∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0) → sureCount ε (commitRule m) n h = 0
  | 0, _, _ => rfl
  | n + 1, h, hR => by
    have hc : commitRule m h = true := by simp [commitRule, hR]
    have hR' : ∀ x : ℝ, ∃ r ∈ (true, x) :: h, r.1 = true ∧ r.2 ≠ 0 := fun x => by
      obtain ⟨r, hr, hr'⟩ := hR
      exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
    simp only [sureCount, hc, ↓reduceIte, sureCount_commitRule_seen m n _ (hR' _), mul_zero,
      add_zero]

-- the expected count of the rule in A before any reward
private lemma sureCount_commitRule (m : ℕ) :
    ∀ n h, ¬ (∃ r ∈ h, r.1 = true ∧ r.2 ≠ 0) →
      sureCount ε (commitRule m) n h = ((n : ℝ) - min n (m - h.countP fun r => r.1)) *
        (1 - ε) ^ min n (m - h.countP fun r => r.1)
  | 0, _, _ => by simp [sureCount]
  | n + 1, h, hR => by
    simp only [sureCount, commitRule, hR, false_or, decide_eq_true_eq]
    split_ifs with hk
    · have h0 : ε * sureCount ε (commitRule m) n ((true, 1 / ε) :: h) = 0 := by
        rcases eq_or_ne ε 0 with he | he
        · rw [he, zero_mul]
        · rw [sureCount_commitRule_seen m n _ ⟨(true, 1 / ε), List.mem_cons_self, rfl,
            one_div_ne_zero he⟩, mul_zero]
      rw [h0, zero_add, sureCount_commitRule m n _ (by rwa [seen_cons_zero])]
      simp only [List.countP_cons, ↓reduceIte]
      have e : min (n + 1) (m - h.countP fun r => r.1) =
          min n (m - (h.countP (fun r => r.1) + 1)) + 1 := by omega
      rw [e, pow_succ]
      push_cast
      ring
    · rw [sureCount_commitRule m n _ (by rwa [seen_cons_sure])]
      simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, add_zero]
      have e1 : m - h.countP (fun r => r.1) = 0 := by omega
      simp only [e1, _root_.min_zero, Nat.cast_zero, sub_zero, pow_zero, mul_one]
      push_cast
      ring

-- one round of a deterministic policy in B
private noncomputable def stepB (π : List (Bool × ℝ) → Bool) (h : List (Bool × ℝ)) :
    List (Bool × ℝ) :=
  (if π h then (true, 0) else (false, 1 / 2)) :: h

-- the number of rare plays as a count in the run
omit ε in
private lemma rareCount_eq_countP :
    ∀ n h, rareCount π n h + h.countP (fun x => x.1) = ((stepB π)^[n] h).countP fun x => x.1
  | 0, _ => by simp [rareCount]
  | n + 1, h => by
    rw [Function.iterate_succ_apply, ← rareCount_eq_countP n (stepB π h)]
    simp only [rareCount, stepB]
    split_ifs
    · simp only [List.countP_cons, ↓reduceIte]
      ring
    · simp

-- the run of a policy in B: lengths, counts and reward sums
omit ε in
private lemma run_facts : ∀ n : ℕ,
    ((stepB π)^[n] []).length = n ∧
    (((stepB π)^[n] []).countP fun x => x.1) + (((stepB π)^[n] []).countP fun x => !x.1) = n ∧
    ((((stepB π)^[n] []).filter fun x => x.1).map Prod.snd).sum = 0 ∧
    ((((stepB π)^[n] []).filter fun x => !x.1).map Prod.snd).sum =
      (((stepB π)^[n] []).countP fun x => !x.1) / 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := run_facts n
    rw [Function.iterate_succ_apply']
    simp only [stepB]
    split_ifs
    · simp [h1, h3, h4]
      omega
    · simp [h1, h3, h4]
      constructor
      · omega
      · ring

-- before every play of the sure arm after its first one, the decision of UCB in B
private lemma exists_sure_play (ε : ℝ) : ∀ n : ℕ,
    2 ≤ (((stepB (ucb ε))^[n] []).countP fun x => !x.1) →
    ∃ j < n, 1 ≤ (((stepB (ucb ε))^[j] []).countP fun x => x.1) ∧
      (((stepB (ucb ε))^[j] []).countP fun x => x.1) ≤
        (((stepB (ucb ε))^[n] []).countP fun x => x.1) ∧
      (((stepB (ucb ε))^[j] []).countP fun x => !x.1) + 1 =
        (((stepB (ucb ε))^[n] []).countP fun x => !x.1) ∧
      ucb ε ((stepB (ucb ε))^[j] []) = false
  | 0 => by simp
  | n + 1 => by
    intro hs
    have IH := exists_sure_play ε n
    rw [Function.iterate_succ_apply'] at hs ⊢
    cases hu : ucb ε ((stepB (ucb ε))^[n] []) with
    | true =>
      simp only [stepB, hu, ↓reduceIte, List.countP_cons, Bool.not_true, Bool.false_eq_true,
        add_zero] at hs ⊢
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := IH hs
      exact ⟨j, by omega, h1, by omega, h3, h4⟩
    | false =>
      simp only [stepB, hu, Bool.false_eq_true, ↓reduceIte, List.countP_cons, Bool.not_false,
        add_zero] at hs ⊢
      refine ⟨n, by omega, ?_, le_rfl, rfl, hu⟩
      by_contra h0
      have hz : (((stepB (ucb ε))^[n] []).countP fun x => x.1) = 0 := by omega
      simp only [ucb, hz, ↓reduceIte] at hu
      exact Bool.noConfusion hu

end Proofs

/-- **For $0 \le \varepsilon \le 1$, a deterministic policy that plays the rare arm $m$ times in
bandit B plays the sure arm at least $(T - m)(1 - \varepsilon)^m$ times in expectation in bandit
A.** As long as the rare arm has paid nothing, the policy sees the same history in A as in B; the
first $m$ plays of the rare arm in A pay nothing with probability $(1 - \varepsilon)^m$, and the
policy then plays the sure arm $T - m$ times. Let $\varepsilon$ be a real number with
$0 \le \varepsilon \le 1$, $\pi$ a deterministic policy, $T$ a number of rounds, $m$ the number of
plays of the rare arm by $\pi$ in $T$ rounds of B, and $S$ the expected number of plays of the sure
arm by $\pi$ in $T$ rounds of A (the rare arm paying $1/\varepsilon$ with weight $\varepsilon$ and
$0$ with weight $1 - \varepsilon$). Then $(T - m)(1 - \varepsilon)^m \le S$.

Source: derived here. -/
theorem le_sureCount {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (π : List (Bool × ℝ) → Bool) (T : ℕ) :
    ((T : ℝ) - rareCount π T []) * (1 - ε) ^ rareCount π T [] ≤ sureCount ε π T [] :=
  le_sureCount_aux π h0 h1 T []


/-- **For $0 \le \varepsilon \le 1$, the least sum of the regrets $R_A + R_B$ over $T$ rounds, over
deterministic policies, is $\frac12 \min_{0 \le m \le T} [m + (T - m)(1 - \varepsilon)^m]$; the rule
that plays the rare arm for good once it pays, and the sure arm once the rare arm has paid nothing
in $m$ plays, attains $\frac12 [m + (T - m)(1 - \varepsilon)^m]$, and no mixture of finitely many
deterministic policies does better.** A policy with $m$ plays of the rare arm in B has $R_B = m/2$
and $R_A \ge (T - m)(1 - \varepsilon)^m / 2$, and the rule meets both with equality. Let
$\varepsilon$ be a real number with $0 \le \varepsilon \le 1$ and $T$ a number of rounds; for a
deterministic policy $\pi$ let $R(\pi) = (S + N)/2$, with $S$ the expected number of plays of the
sure arm in $T$ rounds of A and $N$ the number of plays of the rare arm in $T$ rounds of B; and let
$V = \frac12 \min_{0 \le m \le T} [m + (T - m)(1 - \varepsilon)^m]$. Then:

1. $V$ is the least value of $R(\pi)$ over deterministic policies $\pi$;
2. for every $m \le T$, the rule that plays the rare arm when it has given a nonzero reward or has
   been played fewer than $m$ times, and the sure arm otherwise, has
   $R = \frac12 [m + (T - m)(1 - \varepsilon)^m]$;
3. for every finite family of deterministic policies $\pi_i$ with weights $w_i \ge 0$ summing to
   $1$, $V \le \sum_i w_i R(\pi_i)$.

Source: derived here. -/
theorem isLeast_regretSum {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ) :
    IsLeast (Set.range fun π : List (Bool × ℝ) → Bool => regretSum ε π T)
      ((range (T + 1)).inf' nonempty_range_add_one fun m => (m + ((T : ℝ) - m) * (1 - ε) ^ m) / 2) ∧
    (∀ m ≤ T, regretSum ε (commitRule m) T = (m + ((T : ℝ) - m) * (1 - ε) ^ m) / 2) ∧
    ∀ {ι : Type} (s : Finset ι) (w : ι → ℝ) (π : ι → List (Bool × ℝ) → Bool),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (range (T + 1)).inf' nonempty_range_add_one (fun m => (m + ((T : ℝ) - m) * (1 - ε) ^ m) / 2) ≤
        ∑ i ∈ s, w i * regretSum ε (π i) T := by
  set f : ℕ → ℝ := fun m => (m + ((T : ℝ) - m) * (1 - ε) ^ m) / 2 with hf
  have hcommit : ∀ m ≤ T, regretSum ε (commitRule m) T = f m := fun m hm => by
    have hR : ¬ ∃ r ∈ ([] : List (Bool × ℝ)), r.1 = true ∧ r.2 ≠ 0 := by simp
    simp only [regretSum, hf, rareCount_commitRule m T [] hR, sureCount_commitRule m T [] hR,
      List.countP_nil, Nat.sub_zero, min_eq_right hm]
    ring
  have hlow : ∀ π : List (Bool × ℝ) → Bool,
      (range (T + 1)).inf' nonempty_range_add_one f ≤ regretSum ε π T := fun π => by
    refine (inf'_le f (mem_range.2 (Nat.lt_succ_of_le (rareCount_le π T [])))).trans ?_
    have := le_sureCount_aux π h0 h1 T []
    simp only [hf, regretSum]
    linarith
  refine ⟨⟨?_, ?_⟩, hcommit, fun s w π hw hw1 => ?_⟩
  · obtain ⟨m, hm, hfm⟩ := exists_mem_eq_inf' nonempty_range_add_one f
    exact ⟨commitRule m, (hcommit m (Nat.lt_succ_iff.1 (mem_range.1 hm))).trans hfm.symm⟩
  · rintro _ ⟨π, rfl⟩
    exact hlow π
  · calc (range (T + 1)).inf' nonempty_range_add_one f
        = ∑ i ∈ s, w i * (range (T + 1)).inf' nonempty_range_add_one f := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ ∑ i ∈ s, w i * regretSum ε (π i) T :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlow (π i)) (hw i hi)


/-- **For $0 < \varepsilon < 1$, $T \ge 1$ and $c = \ln(1/(1 - \varepsilon))$, every $m \le T$ has
$m + (T - m)(1 - \varepsilon)^m \ge \min(T/2, (1 + \ln(cT/2))/c)$, and if $cT \ge 1$ some $m \le T$
has $m + (T - m)(1 - \varepsilon)^m \le \ln(cT)/c + 1 + 1/c$.** Here
$(1 - \varepsilon)^m = e^{-cm}$. For $m \ge T/2$ the sum is at least $m$; for $m < T/2$ it is at
least $m + (T/2) e^{-cm}$, which is at least $(1 + \ln(cT/2))/c$ by $e^y \ge 1 + y$; and
$m = \lceil \ln(cT)/c \rceil$ makes $T e^{-cm} \le 1/c$. Let $\varepsilon$ be a real number with
$0 < \varepsilon < 1$, $T \ge 1$ a number of rounds and $c = -\ln(1 - \varepsilon)$. Then:

1. $\min(T/2, (1 + \ln(cT/2))/c) \le m + (T - m)(1 - \varepsilon)^m$ for every $m \le T$;
2. if $cT \ge 1$, there is $m \le T$ with $m + (T - m)(1 - \varepsilon)^m \le \ln(cT)/c + 1 + 1/c$.

Source: derived here. -/
theorem regretSum_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {T : ℕ} (hT : 1 ≤ T) :
    let c := -log (1 - ε)
    (∀ m ≤ T, min ((T : ℝ) / 2) ((1 + log (c * T / 2)) / c) ≤ m + ((T : ℝ) - m) * (1 - ε) ^ m) ∧
    (1 ≤ c * T → ∃ m ≤ T, m + ((T : ℝ) - m) * (1 - ε) ^ m ≤ log (c * T) / c + 1 + 1 / c) := by
  intro c
  have h1e : 0 < 1 - ε := by linarith
  have hc : 0 < c := by
    simp only [c, neg_pos]
    exact Real.log_neg h1e (by linarith)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  -- the powers of `1 - ε` as exponentials
  have hpow : ∀ m : ℕ, (1 - ε) ^ m = Real.exp (-(c * m)) := fun m => by
    rw [show -(c * m) = m * Real.log (1 - ε) by simp only [c]; ring, Real.exp_nat_mul,
      Real.exp_log h1e]
  refine ⟨fun m hm => ?_, fun hcT => ?_⟩
  · have hmT : (m : ℝ) ≤ T := by exact_mod_cast hm
    rcases le_or_gt ((T : ℝ) / 2) m with h2 | h2
    · have : 0 ≤ ((T : ℝ) - m) * (1 - ε) ^ m := mul_nonneg (by linarith) (pow_nonneg h1e.le _)
      exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ?_
      have hA : 0 < c * T / 2 := by positivity
      have hexp := Real.add_one_le_exp (Real.log (c * T / 2) - c * m)
      rw [Real.exp_sub, Real.exp_log hA] at hexp
      have hE : (T : ℝ) / 2 * Real.exp (-(c * m)) =
          1 / c * (c * T / 2 / Real.exp (c * m)) := by
        rw [Real.exp_neg]
        field_simp
      have h3 : (T : ℝ) / 2 * (1 - ε) ^ m ≤ ((T : ℝ) - m) * (1 - ε) ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1e.le _)
      have h4 : (1 + Real.log (c * T / 2) - c * m) / c ≤ (T : ℝ) / 2 * (1 - ε) ^ m := by
        rw [hpow, hE, div_le_iff₀ hc]
        have : 1 / c * (c * ↑T / 2 / Real.exp (c * ↑m)) * c = c * ↑T / 2 / Real.exp (c * ↑m) := by
          field_simp
        rw [this]
        linarith
      have h5 : (1 + Real.log (c * T / 2) - c * m) / c = (1 + Real.log (c * T / 2)) / c - m := by
        field_simp
      linarith
  · have hx : 0 ≤ Real.log (c * T) / c := div_nonneg (Real.log_nonneg hcT) hc.le
    set x := Real.log (c * T) / c
    have hceil := Nat.ceil_lt_add_one hx
    rcases le_or_gt ⌈x⌉₊ T with hm | hm
    · refine ⟨⌈x⌉₊, hm, ?_⟩
      have hmT : (⌈x⌉₊ : ℝ) ≤ T := by exact_mod_cast hm
      have hle : Real.exp (-(c * ⌈x⌉₊)) ≤ Real.exp (-(c * x)) :=
        Real.exp_le_exp.2 (by nlinarith [Nat.le_ceil x])
      have hcx : Real.exp (-(c * x)) = 1 / (c * T) := by
        rw [show c * x = Real.log (c * T) by simp only [x]; field_simp, Real.exp_neg,
          Real.exp_log (by linarith), one_div]
      rw [hpow]
      have h6 : ((T : ℝ) - ⌈x⌉₊) * Real.exp (-(c * ⌈x⌉₊)) ≤ T * (1 / (c * T)) := by
        rw [← hcx]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) ⌈x⌉₊]) hle
          (Real.exp_pos _).le hTpos.le
      have h7 : (T : ℝ) * (1 / (c * T)) = 1 / c := by field_simp
      linarith
    · refine ⟨T, le_rfl, ?_⟩
      have : (T : ℝ) < ⌈x⌉₊ := by exact_mod_cast hm
      have : 0 < 1 / c := by positivity
      simp only [sub_self, zero_mul, add_zero]
      linarith


/-- **For $\varepsilon > 0$ and $T \ge 4$, the optimistic index policy with bonus
$(1/\varepsilon)\sqrt{2 \ln t / n}$ plays the rare arm at least
$\min(T/2, 2 \ln(T/2) / (\varepsilon/2 + \sqrt{2 \ln T / (T/2 - 1)})^2)$ times in $T$ rounds of
bandit B.** In B the rare arm pays $0$ and the sure arm $1/2$ in every round. If the rare arm has
$N < T/2$ plays at the end, the last play of the sure arm came after $t \ge T/2$ plays, at least
$T/2 - 1$ of them of the sure arm, so
$(1/\varepsilon)\sqrt{2 \ln(T/2) / N} < 1/2 + (1/\varepsilon)\sqrt{2 \ln T / (T/2 - 1)}$. Let
$\varepsilon > 0$, $T \ge 4$ a number of rounds, and $N$ the number of plays of the rare arm in $T$
rounds of B by the policy that plays the rare arm first, then the sure arm, and then the rare arm
exactly when
$\mu_s + (1/\varepsilon)\sqrt{2 \ln t / s} \le \mu_r + (1/\varepsilon)\sqrt{2 \ln t / r}$, after $r$
and $s$ plays of the two arms, $t = r + s$, with mean rewards $\mu_r$ and $\mu_s$. Then
$\min(T/2, 2 \ln(T/2) / (\varepsilon/2 + \sqrt{2 \ln T / (T/2 - 1)})^2) \le N$.

Source: the index is that of UCB1, in substance, from P. Auer, N. Cesa-Bianchi and P. Fischer,
*Finite-time analysis of the multiarmed bandit problem*, Machine Learning 47 (2002), scaled here to
the range $[0, 1/\varepsilon]$. Derived here: this bound and its proof. -/
theorem le_rareCount_ucb {ε : ℝ} (h0 : 0 < ε) {T : ℕ} (hT : 4 ≤ T) :
    min ((T : ℝ) / 2) (2 * log ((T : ℝ) / 2) / (ε / 2 + √(2 * log T / ((T : ℝ) / 2 - 1))) ^ 2) ≤
      rareCount (ucb ε) T [] := by
  have hrc : (rareCount (ucb ε) T [] : ℝ) = (((stepB (ucb ε))^[T] []).countP fun x => x.1) := by
    have := rareCount_eq_countP (ucb ε) T []
    simp only [List.countP_nil, add_zero] at this
    rw [this]
  obtain ⟨-, hsum, -, -⟩ := run_facts (ucb ε) T
  rw [hrc]
  have hT4 : (4 : ℝ) ≤ T := by exact_mod_cast hT
  rcases le_or_gt ((T : ℝ) / 2) (((stepB (ucb ε))^[T] []).countP fun x => x.1) with hr | hr
  · exact (min_le_left _ _).trans hr
  refine (min_le_right _ _).trans ?_
  have hrs : ((((stepB (ucb ε))^[T] []).countP fun x => x.1 : ℕ) : ℝ) +
      (((stepB (ucb ε))^[T] []).countP fun x => !x.1 : ℕ) = T := by exact_mod_cast hsum
  have hs2 : 2 ≤ ((stepB (ucb ε))^[T] []).countP fun x => !x.1 := by
    have : (2 : ℝ) ≤ (((stepB (ucb ε))^[T] []).countP fun x => !x.1 : ℕ) := by linarith
    exact_mod_cast this
  obtain ⟨j, hj, hr1, hrj, hsj, hu⟩ := exists_sure_play ε T hs2
  obtain ⟨hlen, hsumj, hR, hS⟩ := run_facts (ucb ε) j
  -- the decision of UCB before the last play of the sure arm
  have hdec : ¬ (1 / 2 + 1 / ε * √(2 * log (j : ℝ) /
        (((stepB (ucb ε))^[j] []).countP fun x => !x.1 : ℕ)) ≤
      1 / ε * √(2 * log (j : ℝ) / (((stepB (ucb ε))^[j] []).countP fun x => x.1 : ℕ))) := by
    have hr0 : (((stepB (ucb ε))^[j] []).countP fun x => x.1) ≠ 0 := by omega
    have hs0 : (((stepB (ucb ε))^[j] []).countP fun x => !x.1) ≠ 0 := by omega
    have hs0' : ((((stepB (ucb ε))^[j] []).countP fun x => !x.1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast hs0
    simp only [ucb, hlen, hr0, hs0, ↓reduceIte, hR, hS, zero_div, zero_add,
      decide_eq_false_iff_not] at hu
    rw [div_div_cancel_left₀ hs0'] at hu
    simpa only [one_div] using hu
  generalize (((stepB (ucb ε))^[T] []).countP fun x => x.1) = r at *
  generalize (((stepB (ucb ε))^[T] []).countP fun x => !x.1) = s at *
  generalize (((stepB (ucb ε))^[j] []).countP fun x => x.1) = rj at *
  generalize (((stepB (ucb ε))^[j] []).countP fun x => !x.1) = sj at *
  -- comparisons of the counts and of the round
  have hrj' : (1 : ℝ) ≤ rj := by exact_mod_cast hr1
  have hrjr : (rj : ℝ) ≤ r := by exact_mod_cast hrj
  have hsjs : (sj : ℝ) + 1 = s := by exact_mod_cast hsj
  have hjT : (j : ℝ) ≤ T := by exact_mod_cast hj.le
  have hjs : (rj : ℝ) + sj = j := by exact_mod_cast hsumj
  have ht1 : (T : ℝ) / 2 ≤ j := by linarith
  have hsj2 : (T : ℝ) / 2 - 1 ≤ sj := by linarith
  have hT2 : (0 : ℝ) < T / 2 - 1 := by linarith
  have hlogj : log ((T : ℝ) / 2) ≤ log (j : ℝ) := Real.log_le_log (by linarith) ht1
  have hlogjT : log (j : ℝ) ≤ log T := Real.log_le_log (by linarith) hjT
  have hlogj0 : 0 ≤ log (j : ℝ) := Real.log_nonneg (by linarith)
  have hlogT2 : 0 ≤ log ((T : ℝ) / 2) := Real.log_nonneg (by linarith)
  have hA : √(2 * log ((T : ℝ) / 2) / r) ≤ √(2 * log (j : ℝ) / rj) := by
    apply Real.sqrt_le_sqrt
    calc 2 * log ((T : ℝ) / 2) / r ≤ 2 * log (j : ℝ) / r :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * log (j : ℝ) / rj :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hrjr
  have hB : √(2 * log (j : ℝ) / sj) ≤ √(2 * log T / ((T : ℝ) / 2 - 1)) := by
    apply Real.sqrt_le_sqrt
    calc 2 * log (j : ℝ) / sj ≤ 2 * log T / sj :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * log T / ((T : ℝ) / 2 - 1) :=
          div_le_div_of_nonneg_left (by linarith) hT2 hsj2
  have hlt : √(2 * log ((T : ℝ) / 2) / r) < ε / 2 + √(2 * log T / ((T : ℝ) / 2 - 1)) := by
    have h1 : 1 / ε * √(2 * log (j : ℝ) / rj) <
        1 / 2 + 1 / ε * √(2 * log (j : ℝ) / sj) := not_le.1 hdec
    have h2 : √(2 * log (j : ℝ) / rj) < ε / 2 + √(2 * log (j : ℝ) / sj) := by
      have := mul_lt_mul_of_pos_left h1 h0
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel h0.ne', one_mul, one_mul] at this
      linarith
    linarith
  have hD : 0 < ε / 2 + √(2 * log T / ((T : ℝ) / 2 - 1)) := by positivity
  have hr0 : (0 : ℝ) < r := by linarith
  have hsq : 2 * log ((T : ℝ) / 2) / r < (ε / 2 + √(2 * log T / ((T : ℝ) / 2 - 1))) ^ 2 := by
    have h := Real.sq_sqrt (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * log ((T : ℝ) / 2)) hr0.le)
    nlinarith [Real.sqrt_nonneg (2 * log ((T : ℝ) / 2) / r)]
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hr0] at hsq
  linarith

end Cslib.MachineLearning.Bandit.RarePayingArm
