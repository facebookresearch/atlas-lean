/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# No-regret learners in the volunteer's dilemma

Each of $n$ players gains $1$ if at least one of them volunteers, and a volunteer pays $c$: the
payoff of player $j$ at a profile $a$ of choices is $[\exists k,\ a_k] - c\,[a_j]$. When every
player keeps its regret small, how often can it happen that nobody volunteers?

* `le_sum_mul_payoff`: in every coarse correlated $\varepsilon$-equilibrium every player's mean
  payoff is at least $1 - c - \varepsilon$.
* `nobody_le`: for $0 \le c < n$, in every coarse correlated $\varepsilon$-equilibrium the
  probability that nobody volunteers is at most $(c(n - 1) + n\varepsilon)/(n - c)$.
* `nobody_frequency_le`: for $0 \le c < n$, over $T \ge 1$ rounds in which every player's regret
  against each fixed action is at most $\varepsilon T$, the fraction of rounds without a volunteer
  is at most $(c(n - 1) + n\varepsilon)/(n - c)$.
* `exists_isCorrelatedEq_nobody`: for $n \ge 1$, $0 \le c \le 1$ and $c < n$, a correlated
  equilibrium has nobody volunteering with probability exactly $c(n - 1)/(n - c)$, and every
  player's mean payoff $1 - c$.
* `rpow_lt_nobody_bound`: for $n \ge 2$ and $0 < c < 1$, $c^{n/(n - 1)} < c(n - 1)/(n - c)$.

**Reading.** For $c = 1/3$ and $2$ players, a correlated equilibrium has nobody volunteering with
probability $1/5$, the largest value over the coarse correlated equilibria and larger than
$c^{n/(n - 1)} = 1/9$, while each player gets the payoff $2/3$ of volunteering in every round.

## References

* A. Diekmann, *Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985).
-/

@[expose] public section

open Finset MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium

namespace MathlibExt.GameTheory.VolunteerLearners

/-- **In every coarse correlated $\varepsilon$-equilibrium of the volunteer's dilemma, every
player's mean payoff is at least $1 - c - \varepsilon$.** Let $n$ players have the payoffs
$[\exists k,\ a_k] - c\,[a_j]$, for real $c$ and $\varepsilon$, and let $\mu$ be weights on the
profiles that form a coarse correlated $\varepsilon$-equilibrium for the costs, the payoffs with the
opposite sign: nonnegative with total one, and no player lowers its mean cost by more than
$\varepsilon$ by choosing one fixed action whatever the profile. Then every player's mean payoff
under $\mu$ is at least $1 - c - \varepsilon$, the payoff of volunteering in every round minus
$\varepsilon$.

Source: in substance the volunteer's dilemma of A. Diekmann, *Volunteer's dilemma*, Journal of
Conflict Resolution 29 (1985). Derived here: the bound. -/
theorem le_sum_mul_payoff {n : ℕ} {c ε : ℝ} {μ : (Fin n → Bool) → ℝ}
    (hμ : IsCoarseCorrelatedEq (fun (j : Fin n) (a : Fin n → Bool) =>
      (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) μ ε) (j : Fin n) :
    1 - c - ε ≤
      ∑ a, μ a * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then c else 0)) := by
  obtain ⟨⟨hpos, hsum⟩, hdev⟩ := hμ
  have h := hdev j true
  have hupd : ∀ a : Fin n → Bool, (if Function.update a j true j = true then c else 0) -
      (if ∃ k, Function.update a j true k = true then (1 : ℝ) else 0) = c - 1 := by
    intro a
    have : ∃ k, Function.update a j true k = true := ⟨j, by simp⟩
    simp [this]
  simp only [hupd, ← sum_mul, hsum, one_mul] at h
  have e : ∑ a, μ a * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then c else 0)) =
      -∑ a, μ a * ((if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [e]
  linarith

-- Someone volunteers exactly when the profile is not the one where nobody does.
private theorem ite_exists_eq {n : ℕ} (a : Fin n → Bool) :
    (if ∃ k, a k = true then (1 : ℝ) else 0) = 1 - if a = (fun _ => false) then 1 else 0 := by
  by_cases h : ∃ k, a k = true
  · have : a ≠ fun _ => false := by
      rintro rfl
      obtain ⟨k, hk⟩ := h
      simp at hk
    simp [h, this]
  · have : a = fun _ => false := by
      funext k
      push Not at h
      simpa using h k
    simp [this]

-- The probability that nobody volunteers, from the mean payoffs.
private theorem nobody_le_of_payoff {n : ℕ} {c ε : ℝ} (hc : 0 ≤ c) (hcn : c < n)
    {μ : (Fin n → Bool) → ℝ} (hpos : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (hpay : ∀ j : Fin n, 1 - c - ε ≤
      ∑ a, μ a * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then c else 0))) :
    μ (fun _ => false) ≤ (c * (n - 1) + n * ε) / (n - c) := by
  have hsome : ∑ a, μ a * (if ∃ k, a k = true then (1 : ℝ) else 0) = 1 - μ (fun _ => false) := by
    simp only [ite_exists_eq, mul_sub, mul_one, sum_sub_distrib, hsum, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  -- the mean number of volunteers is at least the probability that someone volunteers
  have hvol : ∑ a, μ a * (if ∃ k, a k = true then (1 : ℝ) else 0) ≤
      ∑ a, μ a * (#{k | a k = true} : ℝ) := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hpos a)
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      exact_mod_cast card_pos.2 ⟨k, by simp [hk]⟩
    · positivity
  have htot := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hpay j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at htot
  have hrw : ∀ a : Fin n → Bool, ∑ j, μ a * ((if ∃ k, a k = true then (1 : ℝ) else 0) -
      (if a j = true then c else 0)) = n * (μ a * if ∃ k, a k = true then 1 else 0) -
        c * (μ a * #{k | a k = true}) := by
    intro a
    rw [natCast_card_filter]
    simp only [mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [hrw, sum_sub_distrib, ← mul_sum, hsome] at htot
  have hn : (0 : ℝ) < n - c := sub_pos.2 hcn
  rw [le_div_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left hvol hc]

/-- **For $0 \le c < n$, in every coarse correlated $\varepsilon$-equilibrium nobody volunteers with
probability at most $(c(n - 1) + n\varepsilon)/(n - c)$.** Let $n$ players have the payoffs
$[\exists k,\ a_k] - c\,[a_j]$ with $0 \le c < n$, let $\varepsilon$ be real, and let $\mu$ be
weights on the profiles that form a coarse correlated $\varepsilon$-equilibrium for the costs, the
payoffs with the opposite sign: nonnegative with total one, and no player lowers its mean cost by
more than $\varepsilon$ by choosing one fixed action whatever the profile. Then the weight of the
profile in which nobody volunteers is at most $(c(n - 1) + n\varepsilon)/(n - c)$.

Source: derived here. -/
theorem nobody_le {n : ℕ} {c ε : ℝ} (hc : 0 ≤ c) (hcn : c < n) {μ : (Fin n → Bool) → ℝ}
    (hμ : IsCoarseCorrelatedEq (fun (j : Fin n) (a : Fin n → Bool) =>
      (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) μ ε) :
    μ (fun _ => false) ≤ (c * (n - 1) + n * ε) / (n - c) :=
  nobody_le_of_payoff hc hcn hμ.1.1 hμ.1.2 (le_sum_mul_payoff hμ)

/-- **For $0 \le c < n$, learners whose regrets are at most $\varepsilon T$ have no volunteer in a
fraction at most $(c(n - 1) + n\varepsilon)/(n - c)$ of the rounds.** Let $0 \le c < n$,
$\varepsilon$ real and $T \ge 1$ rounds of the volunteer's dilemma with $n$ players be played. If
for every player and every action its regret, its total cost minus the total cost it would have had
by taking that action in every round with the choices of the others unchanged, is at most
$\varepsilon T$, then the fraction of rounds in which nobody volunteers is at most
$(c(n - 1) + n\varepsilon)/(n - c)$.

Source: derived here, with the reduction from regrets to coarse correlated equilibria of the
empirical distribution of play. -/
theorem nobody_frequency_le {n T : ℕ} [NeZero T] {c ε : ℝ} (hc : 0 ≤ c) (hcn : c < n)
    {play : Fin T → Fin n → Bool}
    (hreg : ∀ j b, regret (fun (j : Fin n) (a : Fin n → Bool) =>
      (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) play j b ≤ T * ε) :
    (#{t | play t = fun _ => false} : ℝ) / T ≤ (c * (n - 1) + n * ε) / (n - c) :=
  nobody_le hc hcn (isCoarseCorrelatedEq_empirical hreg)

/-! ### A correlated equilibrium that reaches the bound -/

-- The profile in which player `k` alone volunteers.
private def alone {n : ℕ} (k : Fin n) : Fin n → Bool := fun j => decide (j = k)

-- Means under the law: nobody with weight `p`, player `k` alone with weight `q` for each `k`.
private theorem sum_law {n : ℕ} (p q : ℝ) (f : (Fin n → Bool) → ℝ) :
    ∑ a, (p * (if a = (fun _ => false) then 1 else 0) +
      ∑ k, q * (if a = alone k then 1 else 0)) * f a =
      p * f (fun _ => false) + q * ∑ k, f (alone k) := by
  have e : ∀ a : Fin n → Bool, (p * (if a = (fun _ => false) then 1 else 0) +
      ∑ k, q * (if a = alone k then 1 else 0)) * f a =
      (if a = (fun _ => false) then p * f a else 0) +
        ∑ k, (if a = alone k then q * f a else 0) := by
    intro a
    simp only [add_mul, sum_mul]
    congr 1
    · split_ifs <;> ring
    · refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  simp only [e, sum_add_distrib]
  rw [sum_comm, mul_sum]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

private theorem update_alone_false {n : ℕ} (j : Fin n) :
    Function.update (alone j) j false = fun _ => false := by
  funext m
  by_cases h : m = j
  · subst h; simp
  · simp [alone, h]

private theorem update_false_true {n : ℕ} (j : Fin n) :
    Function.update (fun _ : Fin n => false) j true = alone j := by
  funext m
  by_cases h : m = j
  · subst h; simp [alone]
  · simp [alone, h]

/-- **For $n \ge 1$, $0 \le c \le 1$ and $c < n$, a correlated equilibrium has nobody volunteering
with probability $c(n - 1)/(n - c)$.** Let $n \ge 1$ and $0 \le c \le 1$ with $c < n$. There are
weights $\mu$ on the profiles of $n$ players that form a correlated equilibrium of the volunteer's
dilemma for the costs, the payoffs with the opposite sign, such that:

1. the profile in which nobody volunteers has weight $c(n - 1)/(n - c)$;
2. every player's mean payoff is $1 - c$.

Source: derived here. -/
theorem exists_isCorrelatedEq_nobody {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcn : c < n) :
    ∃ μ, IsCorrelatedEq (fun (j : Fin n) (a : Fin n → Bool) =>
        (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) μ 0 ∧
      μ (fun _ => false) = c * (n - 1) / (n - c) ∧
      ∀ j, ∑ a, μ a * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then c else 0)) =
        1 - c := by
  have hd : (0 : ℝ) < n - c := sub_pos.2 hcn
  set p := c * (n - 1) / (n - c)
  set q := (1 - c) / (n - c)
  set μ : (Fin n → Bool) → ℝ := fun a => p * (if a = (fun _ => false) then 1 else 0) +
    ∑ k, q * (if a = alone k then 1 else 0)
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg hc0 (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)) hd.le
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hd.le
  have hne : ∀ k : Fin n, alone k ≠ fun _ => false := fun k h => by
    have := congrFun h k
    simp [alone] at this
  have hval : μ (fun _ => false) = p := by
    simp only [μ, ↓reduceIte, mul_one]
    rw [sum_eq_zero fun k _ => by simp [(hne k).symm]]
    ring
  refine ⟨μ, ⟨⟨fun a => ?_, ?_⟩, fun j b b' => ?_⟩, hval, fun j => ?_⟩
  · exact add_nonneg (mul_nonneg hp0 (by split_ifs <;> norm_num))
      (sum_nonneg fun k _ => mul_nonneg hq0 (by split_ifs <;> norm_num))
  · have := sum_law (n := n) p q (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [μ]
    rw [this]
    simp only [p, q]
    field_simp
    ring
  · simp only [μ]
    rw [sum_law]
    by_cases hbb : b = b'
    · subst hbb
      have h0 : ∀ a : Fin n → Bool, switchGain (fun (j : Fin n) (a : Fin n → Bool) =>
          (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) j b b a = 0 := by
        intro a
        unfold switchGain
        split_ifs with h
        · rw [← h, Function.update_eq_self, sub_self]
        · rfl
      simp [h0]
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      cases b
      · -- told to abstain, switching to volunteer
        have hsum : ∑ k, switchGain (fun (j : Fin n) (a : Fin n → Bool) =>
            (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) j false true
              (alone k) = ∑ k, (-c + if k = j then c else 0) := by
          refine sum_congr rfl fun k _ => ?_
          unfold switchGain
          by_cases hk : k = j
          · subst hk; simp [alone]
          · have hjk : j ≠ k := Ne.symm hk
            have hex : ∃ m, Function.update (alone k) j true m = true := ⟨j, by simp⟩
            simp [alone, hjk, hk, hex]
            ring
        have hf : switchGain (fun (j : Fin n) (a : Fin n → Bool) =>
            (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) j false true
              (fun _ => false) = 1 - c := by
          unfold switchGain
          simp [update_false_true, alone]
        simp only [Bool.not_false]
        rw [hsum, hf, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_ite_eq']
        simp only [mem_univ, ↓reduceIte, p, q]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (le_of_eq (by ring)) hd.le
      · -- told to volunteer, switching to abstain
        have hsum : ∑ k, switchGain (fun (j : Fin n) (a : Fin n → Bool) =>
            (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) j true false
              (alone k) = ∑ k, (if k = j then c - 1 else 0) := by
          refine sum_congr rfl fun k _ => ?_
          unfold switchGain
          by_cases hk : k = j
          · subst hk
            simp [alone, update_alone_false]
          · have hjk : j ≠ k := Ne.symm hk
            simp [alone, hjk, hk]
        have hf : switchGain (fun (j : Fin n) (a : Fin n → Bool) =>
            (if a j = true then c else 0) - (if ∃ k, a k = true then 1 else 0)) j true false
              (fun _ => false) = 0 := by
          unfold switchGain
          simp
        simp only [Bool.not_true]
        rw [hsum, hf, sum_ite_eq']
        simp only [mem_univ, ↓reduceIte, mul_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
  · simp only [μ]
    rw [sum_law]
    have hsum : ∑ k, ((if ∃ m, alone k m = true then 1 else 0) -
        (if alone k j = true then c else 0)) = ∑ k, (1 - if k = j then c else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp [alone]
      · simp [alone, Ne.symm hk, hk]
    rw [hsum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte, mul_one, Bool.false_eq_true, sub_zero, exists_false,
      mul_zero, zero_add]
    simp only [q]
    field_simp

/-! ### Comparison with the symmetric equilibrium -/

/-- **For $n \ge 2$ and $0 < c < 1$, $c^{n/(n - 1)} < c(n - 1)/(n - c)$.** For every natural number
$n \ge 2$ and every real $c$ with $0 < c < 1$, the number $c^{n/(n - 1)}$ is strictly smaller than
the bound $c(n - 1)/(n - c)$ on the probability that nobody volunteers in a coarse correlated
equilibrium.

Source: Bernoulli's inequality for real exponents, $1 + p s < (1 + s)^p$ for $p > 1$ and
$0 \ne s \ge -1$, in Mathlib's `one_add_mul_self_lt_rpow_one_add`, with $s = 1/c - 1$ and
$p = n/(n - 1)$. In substance, $c^{n/(n - 1)}$ is the probability that nobody volunteers in the
symmetric equilibrium in mixed strategies of A. Diekmann, *Volunteer's dilemma*, Journal of Conflict
Resolution 29 (1985). -/
theorem rpow_lt_nobody_bound {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c ^ ((n : ℝ) / (n - 1)) < c * (n - 1) / (n - c) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hnc : (0 : ℝ) < n - c := by linarith
  have hs : (0 : ℝ) < c⁻¹ - 1 := by linarith [(one_lt_inv₀ hc0).2 hc1]
  have hp : 1 < (n : ℝ) / (n - 1) := (one_lt_div hn1).2 (by linarith)
  -- Bernoulli's inequality with `s = 1 / c - 1` and the exponent `n / (n - 1)`
  have h := one_add_mul_self_lt_rpow_one_add (by linarith) hs.ne' hp
  rw [add_sub_cancel, Real.inv_rpow hc0.le,
    show 1 + (n : ℝ) / (n - 1) * (c⁻¹ - 1) = (c * (n - 1) / (n - c))⁻¹ by
      field_simp
      ring] at h
  exact (inv_lt_inv₀ (by positivity) (Real.rpow_pos_of_pos hc0 _)).1 h

end MathlibExt.GameTheory.VolunteerLearners
