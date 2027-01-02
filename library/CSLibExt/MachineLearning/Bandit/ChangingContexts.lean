/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free exploration with two arms and independent fair context and noise signs

A greedy learner plays what looks best and can stay with the wrong arm for ever. In the model below,
a fresh fair context coin gives each arm an equal chance of being played in each round. How much is
this worth? Here there are two arms with unknown slopes $\theta_1$ and $\theta_2$; in round $t$ a
fair coin gives the context $x_t = \pm 1$, and the played arm $a$ gives the reward $x_t \theta_a +
\sigma_a z_t$, where $z_t = \pm 1$ is another fair coin and $\sigma_a$ a real number; all coins are
independent. A rule chooses a sign $s_t$ from the past rounds and plays the first arm exactly when
$x_t = s_t$. The greedy rule takes for $s_t$ the sign of the difference of the two estimates of the
slopes, each the mean of context times reward over the rounds in which the arm was played.

* For every rule, the arms played and the signed noises $x_t z_t$ of $n$ rounds have the law of $2n$
  independent fair coins: the learner collects the same data as uniformly random plays, whatever it
  believes.
* For the greedy rule, with $\Delta = |\theta_1 - \theta_2|$ and $|\sigma_i| \le c$ for a $c > 0$,
  the mean regret of $n$ rounds is at most $4\Delta / (1 - e^{-\Delta^2/(8c^2)})$, for every $n$:
  the regret stays bounded.
* With the context $x_t = 1$ in every round, the slopes $1/2$ and $1/4$ and the noise scales $1$ and
  $0$, the greedy rule stays with the second arm for ever when the first noise is $-1$, and its mean
  regret over $n$ rounds is at least $(n - 1)/8$.

Why the contexts help: with a wrong sign both contexts lead to the wrong arm, but the arm played
still follows the coin of the context, so each arm is played in half of the rounds on average. A
reading is a population of users with opposite tastes: the learner needs no exploration, the
changing users provide it. Not treated: separate parameters for each context (each context is then a
two-armed bandit of its own, as in the third result), context laws other than the fair coin and the
constant $+1$, and more than two arms.

## Results

* `plays_bijective`: the plays and the signed noises are fair coins.
* `greedy_regret_le`: the bounded regret of the greedy rule.
* `constant_context_regret`: a constant context and a regret that grows linearly.

## Implementation notes

Signs are booleans, with `sgn` the value $\pm 1$, and arms are booleans, `true` for the first arm. A
sequence of coins is a function `Fin n → Bool × Bool`; `obs` gives the observations (arm, context,
reward) of a run, defined by recursion on the round, with the rule reading the observations of the
past rounds; `coin` extends the coins after the last round. The context of a coin is `ctx`: the
first coin for changing contexts, `true` for a constant one. `plays` gives the arms played and the
signed noises, `regret` the regret, and `greedy` the greedy rule with its `estimate`.

## References

* H. Bastani, M. Bayati and K. Khosravi, *Mostly Exploration-Free Algorithms for Contextual
  Bandits*, Management Science 67, 2021 (not read; unverified), on greedy rules in contextual
  bandits.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ChangingContexts

open Finset Real

variable {n : ℕ}

/-! ### Rounds, rules and observations -/

/-- **Sign of a boolean.** The value is $1$ for true and $-1$ for false.

Source: introduced here as notation. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- **Coins of a round.** For a sequence $\omega$ of $n$ pairs of booleans, the pair of round $t$ is
$\omega_t$ when $t < n$ and (true, true) when $t \ge n$; its first entry is the context coin and its
second the noise coin.

Source: introduced here. -/
def coin (ω : Fin n → Bool × Bool) (t : ℕ) : Bool × Bool :=
  if h : t < n then ω ⟨t, h⟩ else (true, true)

/-- **One round of the two-armed bandit with contexts.** There are two arms, the first denoted by
true, with real slopes $\theta_a$ and noise scales $\sigma_a$. In round $t$ a pair of coins $c_t$
gives a context $x_t = \pm 1$ and a noise $z_t = \pm 1$; a sign $s_t = \pm 1$ plays the first arm
exactly when $x_t = s_t$, and the played arm $a$ gives the reward $x_t \theta_a + \sigma_a z_t$.
Here the context is a given function of the pair of coins, and the noise is the second coin. The
observation of the round is the arm played, the context and the reward.

Source: introduced here. -/
def step (θ σ : Bool → ℝ) (ctx : Bool × Bool → Bool) (s : Bool) (c : Bool × Bool) :
    Bool × Bool × ℝ :=
  (ctx c == s, ctx c, sgn (ctx c) * θ (ctx c == s) + σ (ctx c == s) * sgn c.2)

/-- **Observations of a run of the two-armed bandit with contexts.** There are two arms, the first
denoted by true, with real slopes $\theta_a$ and noise scales $\sigma_a$. In round $t$ a pair of
coins $c_t$ gives a context $x_t = \pm 1$ and a noise $z_t = \pm 1$; a sign $s_t = \pm 1$ plays the
first arm exactly when $x_t = s_t$, and the played arm $a$ gives the reward $x_t \theta_a + \sigma_a
z_t$. For a rule that chooses the sign of round $t$ from the observations (arm, context, reward) of
the rounds before $t$, and for coins $\omega_0, \dots, \omega_{n-1}$ followed by the pair (true,
true) after the last round, the observations of a run are defined by recursion on the round. The
observation of round $t$ is the arm played, the context and the reward.

Source: introduced here. -/
noncomputable def obs (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ)
    (ctx : Bool × Bool → Bool) (ω : Fin n → Bool × Bool) (t : ℕ) : Bool × Bool × ℝ :=
  step θ σ ctx (rule t fun s => obs rule θ σ ctx ω s) (coin ω t)
termination_by t
decreasing_by exact s.isLt

/-- **Arms played and signed noises of a run.** There are two arms, the first denoted by true, with
real slopes $\theta_a$ and noise scales $\sigma_a$. In round $t$ a pair of coins $c_t$ gives a
context $x_t = \pm 1$ and a noise $z_t = \pm 1$; a sign $s_t = \pm 1$ plays the first arm exactly
when $x_t = s_t$, and the played arm $a$ gives the reward $x_t \theta_a + \sigma_a z_t$. For a rule
that chooses the sign of round $t$ from the observations (arm, context, reward) of the rounds before
$t$, and for coins $\omega_0, \dots, \omega_{n-1}$ followed by the pair (true, true) after the last
round, the observations of a run are defined by recursion on the round. With the context given by
the first coin, the value at round $t < n$ is the arm played and the signed noise $x_t z_t$, read as
true for $+1$.

Source: introduced here. -/
noncomputable def plays (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ)
    (ω : Fin n → Bool × Bool) : Fin n → Bool × Bool :=
  fun t => ((obs rule θ σ Prod.fst ω t).1, (ω t).1 == (ω t).2)

-- The unfolding of the observations.
private theorem obs_eq (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ)
    (ctx : Bool × Bool → Bool) (ω : Fin n → Bool × Bool) (t : ℕ) :
    obs rule θ σ ctx ω t = step θ σ ctx (rule t fun s => obs rule θ σ ctx ω s) (coin ω t) := by
  rw [obs]

-- The observations up to round `t` depend only on the coins up to round `t`.
private theorem obs_congr (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool)
    (θ σ : Bool → ℝ) (ctx : Bool × Bool → Bool) {ω ω' : Fin n → Bool × Bool} (t : ℕ)
    (h : ∀ s ≤ t, coin ω s = coin ω' s) : obs rule θ σ ctx ω t = obs rule θ σ ctx ω' t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [obs_eq, obs_eq, h t le_rfl]
    congr 2
    funext s
    exact ih s s.isLt fun r hr => h r (hr.trans s.isLt.le)

-- The coin of a round of the game.
private theorem coin_of_lt (ω : Fin n → Bool × Bool) {t : ℕ} (ht : t < n) :
    coin ω t = ω ⟨t, ht⟩ := by
  simp [coin, ht]

/-- **If all context and noise signs are independent fair coins and the first arm is played exactly
when the context agrees with a sign chosen from the past, the plays and signed noises of $n$ rounds
have the law of $2n$ independent fair coins.** There are two arms and $n$ rounds. In each round $t$
two signs $x_t = \pm 1$ and $z_t = \pm 1$, the context and the noise, are given by two coins, and
the coins of the $n$ rounds form one of the $4^n$ sequences of pairs of signs, all with the same
weight. A rule chooses at each round a sign $s_t = \pm 1$ from the observations of the past rounds:
the arms played, the contexts and the rewards. The first arm is played exactly when $x_t = s_t$, and
the played arm $a$ gives the reward $x_t \theta_a + \sigma_a z_t$, for real numbers $\theta_1,
\theta_2$ (the slopes) and $\sigma_1, \sigma_2$. Then, for every rule and all real $\theta_i$ and
$\sigma_i$:

1. the map that sends a sequence of coins to the arms played and the signed noises $x_t z_t$ of the
   $n$ rounds is a bijection of the set of the $4^n$ sequences of pairs of signs onto itself;
2. for every real function $f$ of the arms played and the signed noises, the sum of $f$ over the
   $4^n$ sequences of coins equals the sum of $f$ over all the $4^n$ sequences of pairs of signs.

Source: derived here. Greedy rules in contextual bandits that need little or no exploration are the
subject of H. Bastani, M. Bayati and K. Khosravi, *Mostly Exploration-Free Algorithms for Contextual
Bandits*, Management Science 67, 2021 (not read; unverified). -/
theorem plays_bijective (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ) :
    Function.Bijective (plays (n := n) rule θ σ) ∧
      ∀ f : (Fin n → Bool × Bool) → ℝ, ∑ ω, f (plays rule θ σ ω) = ∑ ω, f ω := by
  have hinj : Function.Injective (plays (n := n) rule θ σ) := by
    intro ω ω' hpl
    have key : ∀ t (ht : t < n), ω ⟨t, ht⟩ = ω' ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have hpast : (fun s : Fin t => obs rule θ σ Prod.fst ω s) =
            fun s : Fin t => obs rule θ σ Prod.fst ω' s := by
          funext s
          refine obs_congr rule θ σ Prod.fst s.val fun r hr => ?_
          have hr' : r < n := by omega
          simp only [coin, hr', dite_true]
          exact ih r (by omega) hr'
        have h1 := congrFun hpl ⟨t, ht⟩
        simp only [plays, Prod.mk.injEq] at h1
        obtain ⟨ha, hw⟩ := h1
        rw [obs_eq, obs_eq, hpast, coin_of_lt ω ht, coin_of_lt ω' ht] at ha
        simp only [step] at ha
        have hx : (ω ⟨t, ht⟩).1 = (ω' ⟨t, ht⟩).1 := by
          revert ha
          cases (ω ⟨t, ht⟩).1 <;> cases (ω' ⟨t, ht⟩).1 <;>
            cases rule t (fun s : Fin t => obs rule θ σ Prod.fst ω' s) <;> simp
        have hz : (ω ⟨t, ht⟩).2 = (ω' ⟨t, ht⟩).2 := by
          rw [hx] at hw
          revert hw
          cases (ω' ⟨t, ht⟩).1 <;> cases (ω ⟨t, ht⟩).2 <;> cases (ω' ⟨t, ht⟩).2 <;> simp
        exact Prod.ext hx hz
    funext t
    exact key t.val t.isLt
  have hbij : Function.Bijective (plays (n := n) rule θ σ) := hinj.bijective_of_finite
  exact ⟨hbij, fun f => hbij.sum_comp f⟩

/-! ### The greedy rule -/

/-- **Regret of a run of the two-armed bandit with contexts.** There are two arms, the first denoted
by true, with real slopes $\theta_a$ and noise scales $\sigma_a$. In round $t$ a pair of coins $c_t$
gives a context $x_t = \pm 1$ and a noise $z_t = \pm 1$; a sign $s_t = \pm 1$ plays the first arm
exactly when $x_t = s_t$, and the played arm $a$ gives the reward $x_t \theta_a + \sigma_a z_t$. For
a rule that chooses the sign of round $t$ from the observations (arm, context, reward) of the rounds
before $t$, and for coins $\omega_0, \dots, \omega_{n-1}$ followed by the pair (true, true) after
the last round, the observations of a run are defined by recursion on the round. The regret of the
run is $\sum_{t < n} \bigl(\max(x_t \theta_1, x_t \theta_2) - x_t \theta_{a_t}\bigr)$, where $a_t$
is the arm played in round $t$.

Source: introduced here. -/
noncomputable def regret (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ)
    (ctx : Bool × Bool → Bool) (ω : Fin n → Bool × Bool) : ℝ :=
  ∑ t : Fin n, (max (sgn (obs rule θ σ ctx ω t).2.1 * θ true)
      (sgn (obs rule θ σ ctx ω t).2.1 * θ false) -
    sgn (obs rule θ σ ctx ω t).2.1 * θ (obs rule θ σ ctx ω t).1)

/-- **Estimate of the slope of an arm.** For observations of $t$ rounds, each an arm, a context
$x_s = \pm 1$ and a reward $r_s$, the estimate of the slope of the arm $i$ is the mean of $x_s r_s$
over the rounds $s$ in which $i$ was played, read as $0$ when there is none.

Source: introduced here. -/
noncomputable def estimate {t : ℕ} (p : Fin t → Bool × Bool × ℝ) (i : Bool) : ℝ :=
  (∑ s, if (p s).1 = i then sgn (p s).2.1 * (p s).2.2 else 0) /
    ((univ.filter fun s => (p s).1 = i).card : ℝ)

/-- **Greedy rule of the two-armed bandit with contexts.** From observations of $t$ rounds, each an
arm, a context $x_s = \pm 1$ and a reward $r_s$, let the estimate of the slope of an arm be the mean
of $x_s r_s$ over the rounds in which it was played, and $0$ if there is none. The rule gives the
sign $+1$ (true) when the estimate of the first arm is at least that of the second, and $-1$
otherwise.

Source: introduced here. -/
noncomputable def greedy (t : ℕ) (p : Fin t → Bool × Bool × ℝ) : Bool :=
  decide (estimate p false ≤ estimate p true)

-- The regret of one round with the sign `s`: `0` if the sign is right, the gap otherwise,
-- whatever the context.
private noncomputable def roundLoss (θ : Bool → ℝ) (s : Bool) : ℝ :=
  if s then max (θ false - θ true) 0 else max (θ true - θ false) 0

-- The regret of one round depends only on the sign.
private theorem round_regret (θ : Bool → ℝ) (x s : Bool) :
    max (sgn x * θ true) (sgn x * θ false) - sgn x * θ (x == s) = roundLoss θ s := by
  cases x <;> cases s <;> simp only [sgn, roundLoss, ite_true, Bool.false_eq_true, ite_false,
    one_mul, neg_mul, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true] <;>
    rcases le_total (θ true) (θ false) with h | h <;>
    simp [h] <;> linarith

-- The regret of a run is the sum of the regrets of the signs.
private theorem regret_eq (rule : (t : ℕ) → (Fin t → Bool × Bool × ℝ) → Bool) (θ σ : Bool → ℝ)
    (ctx : Bool × Bool → Bool) (ω : Fin n → Bool × Bool) :
    regret rule θ σ ctx ω =
      ∑ t : Fin n, roundLoss θ (rule t fun s : Fin t => obs rule θ σ ctx ω s) := by
  refine sum_congr rfl fun t _ => ?_
  rw [obs_eq]
  exact round_regret θ _ _

/-! ### The greedy rule sees only the plays and the signed noises -/

-- The estimate of the slope of the arm `i` computed from the plays and signed noises of the
-- rounds before `t`.
private noncomputable def dataEstimate (θ σ : Bool → ℝ) (d : Fin n → Bool × Bool) (t : ℕ)
    (i : Bool) : ℝ :=
  (∑ s : Fin n, if s.val < t ∧ (d s).1 = i then θ i + σ i * sgn (d s).2 else 0) /
    ((univ.filter fun s : Fin n => s.val < t ∧ (d s).1 = i).card : ℝ)

-- A sum over the rounds before `t` as a sum over all rounds.
private theorem sum_castLE {t : ℕ} (ht : t ≤ n) (F : Fin n → ℝ) :
    ∑ s : Fin t, F (Fin.castLE ht s) = ∑ s : Fin n, if s.val < t then F s else 0 := by
  let g : ℕ → ℝ := fun j => if h : j < n then F ⟨j, h⟩ else 0
  have h1 : ∑ s : Fin t, F (Fin.castLE ht s) = ∑ s : Fin t, g s.val := by
    refine sum_congr rfl fun s _ => ?_
    simp only [g, show s.val < n from lt_of_lt_of_le s.isLt ht, dite_true]
    rfl
  have h2 : ∑ s : Fin n, (if s.val < t then F s else 0) =
      ∑ s : Fin n, if s.val < t then g s.val else 0 := by
    refine sum_congr rfl fun s _ => ?_
    simp [g, s.isLt]
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun j => g j) t,
    Fin.sum_univ_eq_sum_range (fun j => if j < t then g j else 0) n, ← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

-- Context times reward is the slope plus the noise scale times the signed noise.
private theorem sgn_mul_reward (θ σ : Bool → ℝ) (x z a : Bool) :
    sgn x * (sgn x * θ a + σ a * sgn z) = θ a + σ a * sgn (x == z) := by
  cases x <;> cases z <;> simp [sgn] <;> ring

-- The greedy sign of round `t` is computed from the plays and signed noises.
private theorem greedy_obs (θ σ : Bool → ℝ) (ω : Fin n → Bool × Bool) {t : ℕ} (ht : t ≤ n) :
    greedy t (fun s : Fin t => obs greedy θ σ Prod.fst ω s) =
      decide (dataEstimate θ σ (plays greedy θ σ ω) t false ≤
        dataEstimate θ σ (plays greedy θ σ ω) t true) := by
  have hest : ∀ i, estimate (fun s : Fin t => obs greedy θ σ Prod.fst ω s) i =
      dataEstimate θ σ (plays greedy θ σ ω) t i := by
    intro i
    have hnum : ∑ s : Fin t, (if (obs greedy θ σ Prod.fst ω s).1 = i then
        sgn (obs greedy θ σ Prod.fst ω s).2.1 * (obs greedy θ σ Prod.fst ω s).2.2 else 0) =
        ∑ s : Fin n, if s.val < t ∧ (plays greedy θ σ ω s).1 = i then
          θ i + σ i * sgn (plays greedy θ σ ω s).2 else 0 := by
      have : ∀ s : Fin n, (if s.val < t ∧ (plays greedy θ σ ω s).1 = i then
          θ i + σ i * sgn (plays greedy θ σ ω s).2 else 0) =
          if s.val < t then (if (plays greedy θ σ ω s).1 = i then
            θ i + σ i * sgn (plays greedy θ σ ω s).2 else 0) else 0 := fun s => by
        by_cases h : s.val < t <;> simp [h]
      rw [sum_congr rfl fun s _ => this s, ← sum_castLE ht]
      refine sum_congr rfl fun s _ => ?_
      have hs : s.val < n := lt_of_lt_of_le s.isLt ht
      have hc : Fin.castLE ht s = ⟨s.val, hs⟩ := rfl
      have ho := obs_eq greedy θ σ Prod.fst ω s.val
      rw [coin_of_lt ω hs] at ho
      simp only [plays, hc, ho, step]
      split_ifs with ha
      · rw [sgn_mul_reward, ha]
      · rfl
    have hcard : ((univ.filter fun s : Fin t => (obs greedy θ σ Prod.fst ω s).1 = i).card : ℝ) =
        ((univ.filter fun s : Fin n => s.val < t ∧ (plays greedy θ σ ω s).1 = i).card : ℝ) := by
      rw [natCast_card_filter, natCast_card_filter]
      have : ∀ s : Fin n, (if s.val < t ∧ (plays greedy θ σ ω s).1 = i then (1 : ℝ) else 0) =
          if s.val < t then (if (plays greedy θ σ ω s).1 = i then 1 else 0) else 0 := fun s => by
        by_cases h : s.val < t <;> simp [h]
      rw [sum_congr rfl fun s _ => this s, ← sum_castLE ht]
      rfl
    rw [estimate, dataEstimate, hnum, hcard]
  simp only [greedy, hest]

/-! ### A wrong sign needs a large deviation -/

-- A product of exponentials over the plays of the arm `i` before round `t`; it is at least `1`
-- when the estimate of `i` is far on the wrong side.
private noncomputable def tilt (t : ℕ) (i : Bool) (u l Δ : ℝ) (d : Fin n → Bool × Bool) : ℝ :=
  ∏ s : Fin n, if s.val < t ∧ (d s).1 = i then exp (-l * (u * sgn (d s).2 + Δ / 2)) else 1

-- The plays of the arm `i` before round `t`.
private def playsOf (t : ℕ) (i : Bool) (d : Fin n → Bool × Bool) : Finset (Fin n) :=
  univ.filter fun s : Fin n => s.val < t ∧ (d s).1 = i

-- The data estimate with the number of plays and the sum of the signed noises.
private theorem dataEstimate_eq (θ σ : Bool → ℝ) (d : Fin n → Bool × Bool) (t : ℕ) (i : Bool) :
    dataEstimate θ σ d t i = (((playsOf t i d).card : ℝ) * θ i +
      σ i * ∑ s ∈ playsOf t i d, sgn (d s).2) / ((playsOf t i d).card : ℝ) := by
  rw [dataEstimate, ← sum_filter]
  simp only [playsOf, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

-- The tilt as one exponential.
private theorem tilt_eq (t : ℕ) (i : Bool) (u l Δ : ℝ) (d : Fin n → Bool × Bool) :
    tilt t i u l Δ d = exp (-l * (u * ∑ s ∈ playsOf t i d, sgn (d s).2 +
      ((playsOf t i d).card : ℝ) * Δ / 2)) := by
  rw [tilt, ← prod_filter, ← exp_sum]
  congr 1
  calc ∑ s ∈ playsOf t i d, -l * (u * sgn (d s).2 + Δ / 2)
      = ∑ s ∈ playsOf t i d, (-l * u * sgn (d s).2 + -l * Δ / 2) :=
        sum_congr rfl fun s _ => by ring
    _ = -l * u * ∑ s ∈ playsOf t i d, sgn (d s).2 + ((playsOf t i d).card : ℝ) * (-l * Δ / 2) := by
        rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ = _ := by ring

-- If the estimates are in the wrong order, one of them is far on the wrong side.
private theorem far_of_wrong {θ₁ θ₂ σ₁ σ₂ K₁ K₂ S₁ S₂ e : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hS₁ : K₁ = 0 → S₁ = 0) (hS₂ : K₂ = 0 → S₂ = 0)
    (h : e * ((K₁ * θ₁ + σ₁ * S₁) / K₁ - (K₂ * θ₂ + σ₂ * S₂) / K₂) ≤ 0) :
    e * σ₁ * S₁ + K₁ * (e * (θ₁ - θ₂)) / 2 ≤ 0 ∨
      -(e * σ₂) * S₂ + K₂ * (e * (θ₁ - θ₂)) / 2 ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hK₁pos : 0 < K₁ := by
    rcases hK₁.eq_or_lt with h0 | h0
    · rw [← h0, hS₁ h0.symm] at h1
      simp at h1
    · exact h0
  have hK₂pos : 0 < K₂ := by
    rcases hK₂.eq_or_lt with h0 | h0
    · rw [← h0, hS₂ h0.symm] at h2
      simp at h2
    · exact h0
  have e1 : e * ((K₁ * θ₁ + σ₁ * S₁) / K₁) = e * θ₁ + e * σ₁ * S₁ / K₁ := by
    field_simp
  have e2 : e * ((K₂ * θ₂ + σ₂ * S₂) / K₂) = e * θ₂ + e * σ₂ * S₂ / K₂ := by
    field_simp
  have i1 : -(e * (θ₁ - θ₂)) / 2 < e * σ₁ * S₁ / K₁ := by
    rw [lt_div_iff₀ hK₁pos]
    linarith
  have i2 : e * σ₂ * S₂ / K₂ < e * (θ₁ - θ₂) / 2 := by
    rw [div_lt_iff₀ hK₂pos]
    linarith
  rw [mul_sub, e1, e2] at h
  linarith

-- The regret of the greedy sign is at most the gap times the sum of the two tilts.
private theorem roundLoss_le_tilt (θ σ : Bool → ℝ) (d : Fin n → Bool × Bool) (t : ℕ) {l : ℝ}
    (hl : 0 ≤ l) :
    roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)) ≤
      |θ true - θ false| *
        (tilt t true ((if θ false < θ true then 1 else -1) * σ true) l
            |θ true - θ false| d +
          tilt t false (-((if θ false < θ true then 1 else -1) * σ false)) l
            |θ true - θ false| d) := by
  set e : ℝ := if θ false < θ true then 1 else -1 with he
  set Δ := |θ true - θ false| with hΔdef
  have hnn : ∀ i u, 0 ≤ tilt t i u l Δ d := fun i u =>
    prod_nonneg fun s _ => by split_ifs <;> positivity
  have hrhs : 0 ≤ Δ * (tilt t true (e * σ true) l Δ d + tilt t false (-(e * σ false)) l Δ d) :=
    mul_nonneg (abs_nonneg _) (add_nonneg (hnn _ _) (hnn _ _))
  -- the counts and sums of the two arms
  set K₁ : ℝ := ((playsOf t true d).card : ℝ)
  set K₂ : ℝ := ((playsOf t false d).card : ℝ)
  set S₁ := ∑ s ∈ playsOf t true d, sgn (d s).2
  set S₂ := ∑ s ∈ playsOf t false d, sgn (d s).2
  have hS : ∀ i, ((playsOf t i d).card : ℝ) = 0 → ∑ s ∈ playsOf t i d, sgn (d s).2 = 0 :=
    fun i h0 => by
      rw [Nat.cast_eq_zero, card_eq_zero] at h0
      rw [h0, sum_empty]
  -- in the wrong case one tilt is at least `1`
  have hone : e * (dataEstimate θ σ d t true - dataEstimate θ σ d t false) ≤ 0 →
      e * (θ true - θ false) = Δ →
      1 ≤ tilt t true (e * σ true) l Δ d + tilt t false (-(e * σ false)) l Δ d := by
    intro hw hΔ
    rw [dataEstimate_eq, dataEstimate_eq] at hw
    rcases far_of_wrong (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hS true) (hS false) hw
      with h | h
    · have : 1 ≤ tilt t true (e * σ true) l Δ d := by
        rw [tilt_eq, ← hΔ]
        exact one_le_exp (by nlinarith)
      linarith [hnn false (-(e * σ false))]
    · have : 1 ≤ tilt t false (-(e * σ false)) l Δ d := by
        rw [tilt_eq, ← hΔ]
        exact one_le_exp (by nlinarith)
      linarith [hnn true (e * σ true)]
  rcases lt_trichotomy (θ false) (θ true) with hlt | heq | hgt
  · -- the first arm is better
    have he1 : e = 1 := by simp [he, hlt]
    have hΔ : e * (θ true - θ false) = Δ := by
      rw [he1, one_mul, hΔdef, abs_of_pos (by linarith)]
    by_cases hd : dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true
    · simp only [hd, decide_true, roundLoss, ite_true]
      rw [max_eq_right (by linarith)]
      exact hrhs
    · simp only [hd, decide_false, roundLoss, Bool.false_eq_true, ite_false]
      rw [max_eq_left (by linarith)]
      have h1 := hone (by rw [he1, one_mul]; linarith) hΔ
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (θ true - θ false))
      rw [he1, one_mul] at hΔ
      linarith
  · -- the two arms are equal
    have : roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)) = 0 := by
      simp only [roundLoss, heq, sub_self, max_self, ite_self]
    rw [this]
    exact hrhs
  · -- the second arm is better
    have he1 : e = -1 := by simp [he, not_lt.mpr hgt.le]
    have hΔ : e * (θ true - θ false) = Δ := by
      rw [he1, hΔdef, abs_of_neg (by linarith)]
      ring
    by_cases hd : dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true
    · simp only [hd, decide_true, roundLoss, ite_true]
      rw [max_eq_left (by linarith)]
      have h1 := hone (by rw [he1]; linarith) hΔ
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (θ true - θ false))
      rw [he1] at hΔ
      linarith
    · simp only [hd, decide_false, roundLoss, Bool.false_eq_true, ite_false]
      rw [max_eq_right (by linarith)]
      exact hrhs

/-! ### The average of a tilt -/

-- A product over the rounds of one factor before round `t` and another after.
private theorem prod_ite_lt {t : ℕ} (ht : t ≤ n) (a b : ℝ) :
    ∏ s : Fin n, (if s.val < t then a else b) = a ^ t * b ^ (n - t) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < t then a else b) n, prod_ite]
  have h1 : (range n).filter (fun j => j < t) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range n).filter (fun j => ¬ j < t) = Ico t n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, prod_const, prod_const, card_range, Nat.card_Ico]

-- The two exponentials of one play.
private theorem exp_add_exp_le {u c Δ : ℝ} (hc : 0 < c) (hu : |u| ≤ c) :
    exp (-(Δ / (2 * c ^ 2)) * (u * 1 + Δ / 2)) + exp (-(Δ / (2 * c ^ 2)) * (u * -1 + Δ / 2)) ≤
      2 * exp (-Δ ^ 2 / (8 * c ^ 2)) := by
  set l := Δ / (2 * c ^ 2) with hl
  have e1 : exp (-l * (u * 1 + Δ / 2)) = exp (-(l * Δ / 2)) * exp (-(l * u)) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp (-l * (u * -1 + Δ / 2)) = exp (-(l * Δ / 2)) * exp (l * u) := by
    rw [← exp_add]
    congr 1
    ring
  have hcosh : exp (-l * (u * 1 + Δ / 2)) + exp (-l * (u * -1 + Δ / 2)) =
      2 * exp (-(l * Δ / 2)) * cosh (l * u) := by
    rw [e1, e2, cosh_eq]
    ring
  have hu2 : u ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hexp : cosh (l * u) ≤ exp (l ^ 2 * c ^ 2 / 2) := by
    refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    rw [mul_pow]
    have : 0 ≤ l ^ 2 := sq_nonneg l
    nlinarith
  have hcomb : exp (-(l * Δ / 2)) * exp (l ^ 2 * c ^ 2 / 2) = exp (-Δ ^ 2 / (8 * c ^ 2)) := by
    rw [← exp_add]
    congr 1
    rw [hl]
    field_simp
    ring
  rw [hcosh, mul_assoc, ← hcomb]
  have := exp_pos (-(l * Δ / 2))
  gcongr

-- The average of a tilt over the plays and signed noises.
private theorem sum_tilt_le {t : ℕ} (ht : t ≤ n) (i : Bool) {u c Δ : ℝ} (hc : 0 < c)
    (hu : |u| ≤ c) :
    ∑ d : Fin n → Bool × Bool, tilt t i u (Δ / (2 * c ^ 2)) Δ d ≤
      4 ^ n * ((1 + exp (-Δ ^ 2 / (8 * c ^ 2))) / 2) ^ t := by
  set l := Δ / (2 * c ^ 2)
  set q := exp (-Δ ^ 2 / (8 * c ^ 2))
  let f : Fin n → Bool × Bool → ℝ := fun s x =>
    if s.val < t ∧ x.1 = i then exp (-l * (u * sgn x.2 + Δ / 2)) else 1
  have htilt : ∀ d, tilt t i u l Δ d = ∏ s, f s (d s) := fun d => rfl
  have hfac : ∀ s : Fin n, ∑ x, f s x ≤ if s.val < t then 4 * ((1 + q) / 2) else 4 := by
    intro s
    by_cases hs : s.val < t
    · have h := exp_add_exp_le (Δ := Δ) hc hu
      simp only [f, hs, true_and, ite_true, Fintype.sum_prod_type, Fintype.sum_bool]
      cases i <;> simp [sgn] at h ⊢ <;> linarith
    · simp only [f, hs, false_and, ite_false, sum_const, card_univ]
      simp
  have hnn : ∀ s : Fin n, 0 ≤ ∑ x, f s x := fun s =>
    sum_nonneg fun x _ => by simp only [f]; split_ifs <;> positivity
  calc ∑ d : Fin n → Bool × Bool, tilt t i u l Δ d
      = ∏ s, ∑ x, f s x := by
        simp only [htilt]
        exact (Fintype.prod_sum f).symm
    _ ≤ ∏ s : Fin n, (if s.val < t then 4 * ((1 + q) / 2) else 4) :=
        prod_le_prod₀ (fun s _ => hnn s) fun s _ => hfac s
    _ = 4 ^ n * ((1 + q) / 2) ^ t := by
        rw [prod_ite_lt ht, mul_pow, show (4 : ℝ) ^ n = 4 ^ t * 4 ^ (n - t) by
          rw [← pow_add, Nat.add_sub_cancel' ht]]
        ring

/-! ### Bounded regret -/

/-- **With independent fair context and noise signs, the greedy rule has mean regret at most
$4\Delta/(1 - e^{-\Delta^2/(8c^2)})$ over any number of rounds, for two slopes at distance $\Delta$
and noises $\pm\sigma_i$ with $|\sigma_i| \le c$, $c > 0$.** There are two arms and $n$ rounds. In
each round $t$ two signs $x_t = \pm 1$ and $z_t = \pm 1$, the context and the noise, are given by
two coins, and the coins of the $n$ rounds form one of the $4^n$ sequences of pairs of signs, all
with the same weight. A rule chooses at each round a sign $s_t = \pm 1$ from the observations of the
past rounds: the arms played, the contexts and the rewards. The first arm is played exactly when
$x_t = s_t$, and the played arm $a$ gives the reward $x_t \theta_a + \sigma_a z_t$, for real numbers
$\theta_1, \theta_2$ (the slopes) and $\sigma_1, \sigma_2$. The greedy rule estimates the slope of
each arm $i$ by the mean of $x_s r_s$, the context times the reward, over the past rounds $s$ in
which $i$ was played, and by $0$ if there is none; its sign $s_t$ is the sign of the first estimate
minus the second, $+1$ for a tie. The regret of a round is the larger of $x_t \theta_1$ and $x_t
\theta_2$ minus the mean reward $x_t \theta_{a_t}$ of the played arm $a_t$, and the regret of $n$
rounds is the sum over the rounds. Let $\Delta = |\theta_1 - \theta_2|$, and let $c > 0$ with
$|\sigma_1| \le c$ and $|\sigma_2| \le c$. Then, for every number $n$ of rounds, the mean over the
$4^n$ sequences of coins of the regret of the greedy rule is at most $4\Delta / (1 -
e^{-\Delta^2/(8c^2)})$. When $\theta_1 = \theta_2$ the regret is $0$, and the right side, $0/0$, is
read as $0$.

Source: derived here. Greedy rules in contextual bandits that need little or no exploration are the
subject of H. Bastani, M. Bayati and K. Khosravi, *Mostly Exploration-Free Algorithms for Contextual
Bandits*, Management Science 67, 2021 (not read; unverified). -/
theorem greedy_regret_le {θ σ : Bool → ℝ} {c : ℝ} (hc : 0 < c) (hσ : ∀ i, |σ i| ≤ c) :
    (∑ ω : Fin n → Bool × Bool, regret greedy θ σ Prod.fst ω) / 4 ^ n ≤
      4 * |θ true - θ false| / (1 - exp (-(θ true - θ false) ^ 2 / (8 * c ^ 2))) := by
  set Δ := |θ true - θ false| with hΔ
  set e : ℝ := if θ false < θ true then 1 else -1 with he
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hsum : ∑ ω : Fin n → Bool × Bool, regret greedy θ σ Prod.fst ω =
      ∑ t : Fin n, ∑ d : Fin n → Bool × Bool,
      roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)) := by
    simp only [regret_eq]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    refine (sum_congr rfl fun ω _ => by rw [greedy_obs θ σ ω t.isLt.le]).trans ?_
    exact (plays_bijective greedy θ σ).2
      (fun d => roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)))
  by_cases h0 : θ true = θ false
  · have hz : ∀ s, roundLoss θ s = 0 := fun s => by cases s <;> simp [roundLoss, h0]
    rw [hsum]
    simp only [hz, sum_const_zero, zero_div]
    rw [hΔ, h0, sub_self, abs_zero, mul_zero, zero_div]
  · have hΔpos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr h0)
    set q := exp (-(θ true - θ false) ^ 2 / (8 * c ^ 2)) with hq
    have hq' : q = exp (-Δ ^ 2 / (8 * c ^ 2)) := by rw [hΔ, sq_abs]
    have hq1 : q < 1 := by
      rw [hq', exp_lt_one_iff]
      have : 0 < Δ ^ 2 := by positivity
      have : 0 < 8 * c ^ 2 := by positivity
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos ‹0 < Δ ^ 2› this)
    have hq0 : 0 ≤ q := (exp_pos _).le
    set r := (1 + q) / 2 with hr
    have hr1 : r < 1 := by rw [hr]; linarith
    have hr0 : 0 ≤ r := by rw [hr]; linarith
    have he1 : ∀ i, |e * σ i| ≤ c := fun i => by
      rw [abs_mul]
      have : |e| = 1 := by rw [he]; split_ifs <;> simp
      rw [this, one_mul]
      exact hσ i
    have hl : 0 ≤ Δ / (2 * c ^ 2) := by positivity
    have hround : ∀ t : Fin n, ∑ d : Fin n → Bool × Bool,
        roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)) ≤
          Δ * (2 * (4 ^ n * r ^ (t : ℕ))) := by
      intro t
      calc ∑ d : Fin n → Bool × Bool,
            roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true))
          ≤ ∑ d : Fin n → Bool × Bool, Δ *
              (tilt t true (e * σ true) (Δ / (2 * c ^ 2)) Δ d +
                tilt t false (-(e * σ false)) (Δ / (2 * c ^ 2)) Δ d) :=
            sum_le_sum fun d _ => roundLoss_le_tilt θ σ d t hl
        _ = Δ * (∑ d : Fin n → Bool × Bool, tilt t true (e * σ true) (Δ / (2 * c ^ 2)) Δ d +
              ∑ d : Fin n → Bool × Bool,
                tilt t false (-(e * σ false)) (Δ / (2 * c ^ 2)) Δ d) := by
            rw [← mul_sum, sum_add_distrib]
        _ ≤ Δ * (4 ^ n * r ^ (t : ℕ) + 4 ^ n * r ^ (t : ℕ)) := by
            have h1 := sum_tilt_le (t := t) t.isLt.le true hc (he1 true) (Δ := Δ)
            have h2 := sum_tilt_le (t := t) t.isLt.le false hc
              (by rw [abs_neg]; exact he1 false) (u := -(e * σ false)) (Δ := Δ)
            rw [← hq'] at h1 h2
            gcongr
        _ = Δ * (2 * (4 ^ n * r ^ (t : ℕ))) := by ring
    have hgeom : ∑ t : Fin n, r ^ (t : ℕ) ≤ 2 / (1 - q) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) n, geom_sum_eq hr1.ne]
      have : 0 ≤ r ^ n := pow_nonneg hr0 n
      have e1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        rw [← neg_div_neg_eq]
        ring_nf
      have e2 : 2 / (1 - q) = 1 / (1 - r) := by
        rw [hr, show 1 - (1 + q) / 2 = (1 - q) / 2 by ring, one_div_div]
      rw [e1, e2]
      exact (div_le_div_iff_of_pos_right (by linarith)).mpr (by linarith)
    have hstep : ∑ t : Fin n, ∑ d : Fin n → Bool × Bool,
        roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true)) ≤
          2 * Δ * 4 ^ n * (2 / (1 - q)) := by
      calc ∑ t : Fin n, ∑ d : Fin n → Bool × Bool,
            roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true))
          ≤ ∑ t : Fin n, Δ * (2 * (4 ^ n * r ^ (t : ℕ))) := sum_le_sum fun t _ => hround t
        _ = 2 * Δ * 4 ^ n * ∑ t : Fin n, r ^ (t : ℕ) := by
            rw [mul_sum]
            exact sum_congr rfl fun t _ => by ring
        _ ≤ 2 * Δ * 4 ^ n * (2 / (1 - q)) := by
            gcongr
    have hq1' : 0 < 1 - q := by linarith
    rw [hsum, div_le_div_iff₀ h4 hq1']
    calc (∑ t : Fin n, ∑ d : Fin n → Bool × Bool,
          roundLoss θ (decide (dataEstimate θ σ d t false ≤ dataEstimate θ σ d t true))) *
            (1 - q)
        ≤ 2 * Δ * 4 ^ n * (2 / (1 - q)) * (1 - q) :=
          mul_le_mul_of_nonneg_right hstep hq1'.le
      _ = 4 * Δ * 4 ^ n := by
          field_simp
          ring

/-! ### The same context in every round -/

-- The run with the constant context when the first noise is `-1`: the first arm gives `-1/2` in
-- the first round, and the second arm, giving `1/4`, is played in every later round.
private theorem obs_constant {ω : Fin n → Bool × Bool} (hz : (coin ω 0).2 = false) (t : ℕ)
    (ht : t < n) :
    obs greedy (fun i => if i then 1 / 2 else 1 / 4) (fun i => if i then 1 else 0)
        (fun _ => true) ω t = if t = 0 then (true, true, -1 / 2) else (false, true, 1 / 4) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    set p : Fin t → Bool × Bool × ℝ := fun s => obs greedy (fun i => if i then 1 / 2 else 1 / 4)
      (fun i => if i then 1 else 0) (fun _ => true) ω s with hp
    have hps : ∀ s : Fin t,
        p s = if s.val = 0 then (true, true, -1 / 2) else (false, true, 1 / 4) :=
      fun s => ih s s.isLt (by omega)
    rw [obs_eq]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · -- the first round: a tie, the first arm, the reward `1/2 - 1`
      subst h0
      have hg : greedy 0 p = true := by simp [greedy, estimate]
      rw [hg, ← hz]
      simp only [step, beq_self_eq_true, ite_true]
      norm_num [sgn, hz]
    · -- a later round: the estimate of the first arm is `-1/2`, the other one is not negative
      have hneg : estimate p true < 0 := by
        have hnum : ∑ s : Fin t, (if (p s).1 = true then sgn (p s).2.1 * (p s).2.2 else 0) =
            -1 / 2 := by
          rw [sum_eq_single ⟨0, hpos⟩]
          · rw [hps]
            norm_num [sgn]
          · intro s _ hs
            have : s.val ≠ 0 := fun h => hs (Fin.ext h)
            simp [hps, this]
          · simp
        have hcard : 0 < ((univ.filter fun s => (p s).1 = true).card : ℝ) := by
          have : (⟨0, hpos⟩ : Fin t) ∈ univ.filter fun s => (p s).1 = true := by
            rw [mem_filter, hps]
            simp
          exact_mod_cast card_pos.mpr ⟨_, this⟩
        rw [estimate, hnum]
        exact div_neg_of_neg_of_pos (by norm_num) hcard
      have hnn : 0 ≤ estimate p false := by
        refine div_nonneg (sum_nonneg fun s _ => ?_) (Nat.cast_nonneg _)
        rw [hps]
        split_ifs <;> simp_all [sgn]
      have hg : greedy t p = false := by
        simp only [greedy, decide_eq_false_iff_not, not_le]
        linarith
      rw [hg]
      simp only [hpos.ne', ↓reduceIte, step]
      norm_num [sgn]

-- The number of runs whose first noise is `-1`.
private theorem sum_first_noise (m : ℕ) :
    ∑ ω : Fin (m + 1) → Bool × Bool, (if (ω 0).2 = false then (1 : ℝ) else 0) = 2 * 4 ^ m := by
  let g : Fin (m + 1) → Bool × Bool → ℝ := fun s c =>
    if s = 0 then (if c.2 = false then 1 else 0) else 1
  have h1 : ∀ ω : Fin (m + 1) → Bool × Bool,
      (if (ω 0).2 = false then (1 : ℝ) else 0) = ∏ s, g s (ω s) := by
    intro ω
    rw [Fin.prod_univ_succ]
    simp [g, Fin.succ_ne_zero]
  rw [sum_congr rfl fun ω _ => h1 ω, ← Fintype.prod_sum, Fin.prod_univ_succ]
  have h2 : (univ.filter fun x : Bool × Bool => x.2 = false).card = 2 := by decide
  simp [g, Fin.succ_ne_zero, h2]

/-- **With the same context in every round the mean regret of the greedy rule can grow linearly:
for slopes $1/2$ and $1/4$ and noises $\pm 1$ and $0$ it is at least $(n - 1)/8$ over $n$ rounds.**
There are two arms and $n$ rounds. The context is $x_t = 1$ in every round, and in each round a
coin gives the noise $z_t = \pm 1$; the coins of the $n$ rounds form one of $4^n$ equally weighted
sequences of pairs of signs, of which the second sign of each pair is the noise. The played arm $a$
gives the reward $\theta_a + \sigma_a z_t$, with $\theta_1 = 1/2$, $\theta_2 = 1/4$, $\sigma_1 = 1$
and $\sigma_2 = 0$, and the first arm is played exactly when the sign of the greedy rule is $+1$.
The greedy rule estimates the slope of each arm $i$ by the mean of $x_s r_s$, the context times the
reward, over the past rounds $s$ in which $i$ was played, and by $0$ if there is none; its sign
$s_t$ is the sign of the first estimate minus the second, $+1$ for a tie. The regret of a round is
the larger of $x_t \theta_1$ and $x_t \theta_2$ minus the mean reward $x_t \theta_{a_t}$ of the
played arm $a_t$, and the regret of $n$ rounds is the sum over the rounds. Then:

1. if the first noise is $-1$, the second arm is played in every round after the first;
2. the mean over the $4^n$ sequences of coins of the regret of $n$ rounds is at least $(n - 1)/8$.

Source: derived here. Greedy rules in contextual bandits that need little or no exploration are the
subject of H. Bastani, M. Bayati and K. Khosravi, *Mostly Exploration-Free Algorithms for Contextual
Bandits*, Management Science 67, 2021 (not read; unverified). -/
theorem constant_context_regret :
    (∀ ω : Fin n → Bool × Bool, (coin ω 0).2 = false → ∀ t : Fin n, 0 < t.val →
      (obs greedy (fun i => if i then 1 / 2 else 1 / 4) (fun i => if i then 1 else 0)
        (fun _ => true) ω t).1 = false) ∧
    ((n : ℝ) - 1) / 8 ≤
      (∑ ω : Fin n → Bool × Bool, regret greedy (fun i => if i then 1 / 2 else 1 / 4)
        (fun i => if i then 1 else 0) (fun _ => true) ω) / 4 ^ n := by
  refine ⟨fun ω hz t ht => ?_, ?_⟩
  · rw [obs_constant hz t t.isLt]
    simp [ht.ne']
  · have h4 : (0 : ℝ) < 4 ^ n := by positivity
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [regret]
      norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      set θ : Bool → ℝ := fun i => if i then 1 / 2 else 1 / 4
      set σ : Bool → ℝ := fun i => if i then 1 else 0
      -- every term of the regret is nonnegative
      have hterm : ∀ (ω : Fin (m + 1) → Bool × Bool) (t : Fin (m + 1)),
          0 ≤ max (sgn (obs greedy θ σ (fun _ => true) ω t).2.1 * θ true)
              (sgn (obs greedy θ σ (fun _ => true) ω t).2.1 * θ false) -
            sgn (obs greedy θ σ (fun _ => true) ω t).2.1 *
              θ (obs greedy θ σ (fun _ => true) ω t).1 := by
        intro ω t
        rcases Bool.eq_false_or_eq_true (obs greedy θ σ (fun _ => true) ω t).1 with h | h <;>
          rw [h] <;> simp only [sub_nonneg, le_max_left, le_max_right]
      -- a run whose first noise is `-1` has regret `m / 4`
      have hrun : ∀ ω : Fin (m + 1) → Bool × Bool,
          (if (ω 0).2 = false then (m : ℝ) / 4 else 0) ≤ regret greedy θ σ (fun _ => true) ω := by
        intro ω
        split_ifs with hz
        · have hz' : (coin ω 0).2 = false := by rw [coin_of_lt ω (by omega)]; exact hz
          rw [regret, Fin.sum_univ_succ]
          have hrest : ∀ i : Fin m,
              max (sgn (obs greedy θ σ (fun _ => true) ω (Fin.succ i)).2.1 * θ true)
                (sgn (obs greedy θ σ (fun _ => true) ω (Fin.succ i)).2.1 * θ false) -
              sgn (obs greedy θ σ (fun _ => true) ω (Fin.succ i)).2.1 *
                θ (obs greedy θ σ (fun _ => true) ω (Fin.succ i)).1 = 1 / 4 := by
            intro i
            rw [obs_constant hz' _ (Fin.succ i).isLt]
            simp only [Fin.val_succ, Nat.add_one_ne_zero, ite_false]
            norm_num [sgn, θ]
          rw [sum_congr rfl fun i _ => hrest i, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have := hterm ω 0
          linarith
        · exact sum_nonneg fun t _ => hterm ω t
      have hcount := sum_first_noise m
      rw [le_div_iff₀ h4]
      calc ((↑(m + 1) : ℝ) - 1) / 8 * 4 ^ (m + 1)
          = ∑ ω : Fin (m + 1) → Bool × Bool, (if (ω 0).2 = false then (m : ℝ) / 4 else 0) := by
            have : ∀ ω : Fin (m + 1) → Bool × Bool,
                (if (ω 0).2 = false then (m : ℝ) / 4 else 0) =
                  (m : ℝ) / 4 * (if (ω 0).2 = false then 1 else 0) := fun ω => by
              split_ifs <;> ring
            rw [sum_congr rfl fun ω _ => this ω, ← mul_sum, hcount]
            push_cast
            ring
        _ ≤ ∑ ω : Fin (m + 1) → Bool × Bool, regret greedy θ σ (fun _ => true) ω :=
            sum_le_sum fun ω _ => hrun ω

end Cslib.MachineLearning.Bandit.ChangingContexts
