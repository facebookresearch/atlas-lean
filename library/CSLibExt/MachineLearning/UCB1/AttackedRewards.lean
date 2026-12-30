/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UCB1.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # UCB1 shown target rewards ≥ c > 0 and 0 otherwise: ≤ 1 + 2 ln T/c² plays per other arm by T

UCB1 plays each arm once, in any order, and then an arm of largest index, the empirical mean of its
rewards plus the bonus $\sqrt{2 \ln t / n}$ after $t$ plays of which $n$ were of that arm, with ties
broken in any way. An attacker who sees which arm is played shows the reward $0$ for every arm other
than a target arm $a$, and the true reward for $a$, whose rewards are all at least $c > 0$. Then,
whatever the true rewards of the other arms, every run of UCB1 plays each of them at most
$1 + 2 \ln T / c^2$ times in its first $T$ plays, so it plays $a$ at least
$T - (K - 1)(1 + 2 \ln T / c^2)$ times among $K$ arms, and the attacker changes the rewards by at
most $(K - 1)(1 + 2 \ln T / c^2)$ in total when the true rewards of the other arms lie in $[-1, 1]$;
for $T = 0$, $\ln 0$ is read as $0$. With two arms, $c = 1/2$ and $T = 10^6$, the run that breaks
ties toward the least index plays the other arm at most $111$ times, even when all its true rewards
are $1$.

**Setting.** The rewards are given as stacks: the $m$-th play of arm $j$, counted from $0$, yields
the entry $x(j, m)$ of the stack of arm $j$, as in the runs of UCB1 on reward stacks. The attacked
stacks are $x(a, m)$ for the target arm and $0$ for every other arm.

* `count_le_of_rewards_le`: for all stacks in which every reward of an arm $a$ is at least $c$ and
  every reward of an arm $j$ at most $u < c$, every run of UCB1 plays $j$ at most
  $1 + 2 \ln T / (c - u)^2$ times in its first $T$ plays.
* `attack_zeroOtherArms`: for every target arm $a$ whose rewards are at least $c > 0$, every run of
  UCB1 on the attacked stacks plays every other arm at most $1 + 2 \ln T / c^2$ times and the target
  at least $T - (K - 1)(1 + 2 \ln T / c^2)$ times in its first $T$ plays, and the total change of
  the rewards it observes is at most $(K - 1)(1 + 2 \ln T / c^2)$ when the true rewards of the other
  arms lie in $[-1, 1]$.

**Reading.** When the target's rewards are all at least $c > 0$, leaving them unchanged and
reporting $0$ on every other arm makes UCB1 play the target in all but at most
$(K - 1)(1 + 2 \ln T / c^2)$ of its first $T$ plays, whatever the other arms' true rewards. If those
rewards lie in $[-1, 1]$, the same bound holds for the total absolute change.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
  Machine Learning 47 (2002).
* K.-S. Jun, L. Li, Y. Ma and X. Zhu, *Adversarial attacks on stochastic bandits*, Advances in
  Neural Information Processing Systems 31 (NeurIPS), 2018.
-/

@[expose] public section

namespace Cslib.MachineLearning.UCB1.AttackedRewards

open Cslib.MachineLearning.UCB1 Real Finset

variable {K : ℕ}

-- After at most `K` plays, every arm has been played at most once.
private lemma count_le_one_of_le {x : Fin K → ℕ → ℝ} {A : ℕ → Fin K} (hA : IsUCB1Run x A)
    (j : Fin K) {t : ℕ} (ht : t ≤ K) : Nat.count (A · = j) t ≤ 1 :=
  (Nat.count_monotone _ ht).trans (hA.1 j).le

-- After at least `K` plays, every arm has been played at least once.
private lemma one_le_count_of_le {x : Fin K → ℕ → ℝ} {A : ℕ → Fin K} (hA : IsUCB1Run x A)
    (j : Fin K) {t : ℕ} (ht : K ≤ t) : 1 ≤ Nat.count (A · = j) t :=
  (hA.1 j).ge.trans (Nat.count_monotone _ ht)

/-- **For stacks in which every reward of an arm $a$ is at least $c$ and every reward of an arm $j$
at most $u < c$, every run of UCB1 plays $j$ at most $1 + 2 \ln T / (c - u)^2$ times in its first
$T$ plays.** Let $x$ be reward stacks on $K$ arms, where the $m$-th play of arm $k$ yields
$x(k, m)$, and let $c > u$ be real numbers with $x(a, m) \ge c$ and $x(j, m) \le u$ for every $m$.
For every run of UCB1 on $x$, which plays each arm once, in any order, and then an arm of largest
index, with ties broken in any way, and for every $T$, the number of plays of $j$ among the first
$T$ plays is at most $1 + 2 \ln T / (c - u)^2$, where $\ln 0$ is read as $0$.

Source: derived here, for the algorithm of P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time
analysis of the multiarmed bandit problem*, Machine Learning 47 (2002). -/
theorem count_le_of_rewards_le (x : Fin K → ℕ → ℝ) (A : ℕ → Fin K) (hA : IsUCB1Run x A)
    (a j : Fin K) (u c : ℝ) (huc : u < c) (ha : ∀ m, c ≤ x a m) (hj : ∀ m, x j m ≤ u)
    (T : ℕ) : (Nat.count (A · = j) T : ℝ) ≤ 1 + 2 * log T / (c - u) ^ 2 := by
  have hcu : 0 < c - u := by linarith
  have hlogmono : ∀ t : ℕ, 2 * log t / (c - u) ^ 2 ≤ 2 * log ((t : ℝ) + 1) / (c - u) ^ 2 := by
    intro t
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have := log_le_log (by exact_mod_cast ht) (by linarith : (t : ℝ) ≤ (t : ℝ) + 1)
      linarith
  -- at a play of `j` after `t ≥ K` plays, `j` had been played at most `2 log t / (c - u)²` times
  have hplay : ∀ t, K ≤ t → A t = j →
      (Nat.count (A · = j) t : ℝ) ≤ 2 * log t / (c - u) ^ 2 := by
    intro t ht hAt
    set n := Nat.count (A · = j) t with hn
    set na := Nat.count (A · = a) t with hna
    have hn1 : 1 ≤ n := one_le_count_of_le hA j ht
    have hna1 : 1 ≤ na := one_le_count_of_le hA a ht
    have hidx := hA.2 t ht a
    rw [hAt] at hidx
    have hmean_a : c ≤ (∑ m ∈ range na, x a m) / na := by
      rw [le_div_iff₀ (by exact_mod_cast hna1)]
      have := Finset.card_nsmul_le_sum (range na) (x a) c fun m _ => ha m
      simpa [mul_comm] using this
    have hmean_j : (∑ m ∈ range n, x j m) / n ≤ u := by
      rw [div_le_iff₀ (by exact_mod_cast hn1)]
      have := Finset.sum_le_card_nsmul (range n) (x j) u fun m _ => hj m
      simpa [mul_comm] using this
    have hbonus_a : 0 ≤ √(2 * log t / na) := sqrt_nonneg _
    have hroot : c - u ≤ √(2 * log t / n) := by
      change (∑ m ∈ range na, x a m) / na + √(2 * log t / na) ≤
        (∑ m ∈ range n, x j m) / n + √(2 * log t / n) at hidx
      linarith
    have hsq : (c - u) ^ 2 ≤ 2 * log t / n := by
      have h := pow_le_pow_left₀ hcu.le hroot 2
      rwa [sq_sqrt] at h
      by_contra hneg
      push Not at hneg
      rw [sqrt_eq_zero'.2 hneg.le] at hroot
      linarith
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by exact_mod_cast hn1)] at hsq
    linarith
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.count_succ]
    by_cases hAT : A T = j
    · simp only [hAT, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      by_cases hK : K ≤ T
      · linarith [hplay T hK hAT, hlogmono T]
      · have h1 := count_le_one_of_le hA j (t := T + 1) (by omega)
        rw [Nat.count_succ] at h1
        simp only [hAT, ↓reduceIte] at h1
        have h0 : Nat.count (A · = j) T = 0 := by omega
        rw [h0, Nat.cast_zero, zero_add]
        have : 0 ≤ 2 * log ((T : ℝ) + 1) / (c - u) ^ 2 := by
          apply div_nonneg _ (by positivity)
          have := log_nonneg (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)] :
            (1 : ℝ) ≤ (T : ℝ) + 1)
          linarith
        linarith
    · simp only [hAT, ↓reduceIte, Nat.cast_add, add_zero]
      linarith [hlogmono T]

-- The plays of the arms add up to the number of plays.
private lemma sum_count (A : ℕ → Fin K) (T : ℕ) : ∑ j, Nat.count (A · = j) T = T := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Nat.count_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

/-- **Under the attack that shows the reward $0$ for every arm other than a target arm $a$ whose
rewards are at least $c > 0$, every run of UCB1 plays every other arm at most $1 + 2 \ln T / c^2$
times in its first $T$ plays, at a total change of rewards at most $(K - 1)(1 + 2 \ln T / c^2)$ when
the true rewards of the other arms lie in $[-1, 1]$.** Let $x$ be reward stacks on $K$ arms, $a$ an
arm and $c > 0$ with $x(a, m) \ge c$ for every $m$, and let the attacked stacks be $x(a, m)$ for arm
$a$ and $0$ for every other arm. For every run of UCB1 on the attacked stacks, which plays each arm
once, in any order, and then an arm of largest index, with ties broken in any way, and for every
$T$, with $\ln 0$ read as $0$:

1. every arm other than $a$ is played at most $1 + 2 \ln T / c^2$ times among the first $T$ plays;
2. the arm $a$ is played at least $T - (K - 1)(1 + 2 \ln T / c^2)$ times among them;
3. if $|x(j, m)| \le 1$ for every arm $j \ne a$ and every $m$, the sum over the arms $j$ and over
   the plays $m$ of $j$ among the first $T$ plays of $|x(j, m) - y(j, m)|$, where $y$ is the
   attacked stack, is at most $(K - 1)(1 + 2 \ln T / c^2)$.

Source: for stochastic bandits, high-probability upper bounds of at most logarithmic order on both
non-target plays and total cost for an adaptive attack on a UCB policy are credited in substance to
K.-S. Jun, L. Li, Y. Ma and X. Zhu, *Adversarial attacks on stochastic bandits*, Advances in Neural
Information Processing Systems 31 (NeurIPS), 2018. Derived here: the pathwise bounds for leaving the
target's rewards unchanged and reporting zero on every other arm. -/
theorem attack_zeroOtherArms (x : Fin K → ℕ → ℝ) (a : Fin K) (c : ℝ) (hc : 0 < c)
    (ha : ∀ m, c ≤ x a m) (A : ℕ → Fin K)
    (hA : IsUCB1Run (fun j m => if j = a then x j m else 0) A) (T : ℕ) :
    (∀ j ≠ a, (Nat.count (A · = j) T : ℝ) ≤ 1 + 2 * log T / c ^ 2) ∧
    (T : ℝ) - ((K : ℝ) - 1) * (1 + 2 * log T / c ^ 2) ≤ Nat.count (A · = a) T ∧
    ((∀ j ≠ a, ∀ m, |x j m| ≤ 1) →
      ∑ j, ∑ m ∈ range (Nat.count (A · = j) T), |x j m - (if j = a then x j m else 0)| ≤
        ((K : ℝ) - 1) * (1 + 2 * log T / c ^ 2)) := by
  have hone : ∀ j ≠ a, (Nat.count (A · = j) T : ℝ) ≤ 1 + 2 * log T / c ^ 2 := by
    intro j hj
    have h := count_le_of_rewards_le _ A hA a j 0 c hc (fun m => by simp [ha m])
      (fun m => by simp [hj]) T
    simpa using h
  have hcard : ((Finset.univ.erase a).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Fin.pos a), Nat.cast_one]
  have hsum_other : ∑ j ∈ Finset.univ.erase a, (Nat.count (A · = j) T : ℝ) ≤
      ((K : ℝ) - 1) * (1 + 2 * log T / c ^ 2) := by
    rw [← hcard, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j hj => hone j (Finset.ne_of_mem_erase hj)
  refine ⟨hone, ?_, fun hx => ?_⟩
  · have htot : (T : ℝ) = Nat.count (A · = a) T +
        ∑ j ∈ Finset.univ.erase a, (Nat.count (A · = j) T : ℝ) := by
      rw [Finset.add_sum_erase _ (fun j => (Nat.count (A · = j) T : ℝ)) (Finset.mem_univ a)]
      exact_mod_cast (sum_count A T).symm
    linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, sub_self, abs_zero, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_le_sum fun j hj => ?_).trans hsum_other
    have hja : j ≠ a := Finset.ne_of_mem_erase hj
    simp only [hja, ↓reduceIte, sub_zero]
    calc ∑ m ∈ range (Nat.count (A · = j) T), |x j m|
        ≤ ∑ _m ∈ range (Nat.count (A · = j) T), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => hx j hja m
      _ = Nat.count (A · = j) T := by simp

end Cslib.MachineLearning.UCB1.AttackedRewards
