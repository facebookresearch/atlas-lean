/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.BehavioralNash
public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability
import Mathlib.Tactic

/-!
# Kuhn poker: the value of the game and its equilibria in behavior strategies

In Kuhn poker each of two players stakes one chip and receives one of the three cards $J < Q < K$;
the first player bets one chip or checks, the second player answers, and the higher card wins the
pot unless someone folds. What can the first player, who has to move first, expect to win, and how
should each player bet, call and bluff?

* `kuhnPoker`: the game as a tree of chance, decisions and payoffs, on
  `MathlibExt.GameTheory.ExtensiveFormGame`.
* `firstStrategy`: the first player's strategies with a parameter $\alpha \in [0, 1/3]$: bet with
  $J$ with probability $\alpha$, never with $Q$, with $K$ with probability $3\alpha$; after a check
  and a bet, fold with $J$, call with $Q$ with probability $\alpha + 1/3$, call with $K$.
* `secondStrategy`: the second player's strategy: call a bet with $K$, with $Q$ with probability
  $1/3$, never with $J$; after a check, bet with $K$, with $J$ with probability $1/3$, never with
  $Q$.
* `kuhnPoker_guarantees`: each `firstStrategy` with parameter $\alpha$ guarantees the first player
  at least $-1/18$ against every behavior strategy, and `secondStrategy` holds every behavior
  strategy of the first player to at most $-1/18$.
* `expectedPayoff_kuhnPoker_one`: the game is zero-sum.
* `isBehavioralNash_kuhnPoker`: for every $\alpha \in [0, 1/3]$ the two strategies form a Nash
  equilibrium in behavior strategies, with payoff $-1/18$ for the first player.

**Reading.** The value of Kuhn poker for the first player is $-1/18$: it can secure $-1/18$ and
cannot secure more, so moving first costs it $1/18$ of a chip per hand on average. Every
$\alpha \in [0, 1/3]$ gives an equilibrium. In each of these equilibria the first player bluffs with
$J$ with probability $\alpha$ and bets with $K$ three times as often, while the second player bluffs
with $J$ after a check with probability $1/3$ and calls a bet with $Q$ with probability $1/3$.

Nothing is claimed about other optimal strategies: the theorems do not say that these are all
the equilibria.

## References

* H. W. Kuhn, *A simplified two-person poker*, in H. W. Kuhn and A. W. Tucker (eds.),
  *Contributions to the Theory of Games*, Vol. I, Annals of Mathematics Studies 24, Princeton
  University Press (1950), 97–103.
-/

@[expose] public section

namespace MathlibExt.GameTheory.KuhnPoker

open Finset
open scoped NNReal ENNReal
open MathlibExt.GameTheory.ExtensiveFormGame (BehaviorStrategy IsBehavioralNash Leaf reach
  behaviorDistribution_apply)

/-- **Kuhn poker: two players, three cards $J < Q < K$, one card dealt to each, a stake of $1$ each
and bets of $1$, as a game tree.** In Kuhn poker each of two players stakes $1$ and receives one of
the three cards $J < Q < K$, the six ordered deals of two different cards being equally likely. The
first player bets $1$ or checks. After a bet the second player calls, betting $1$, or folds; after a
check it bets $1$ or checks, and after a check and a bet the first player calls or folds. A player
who folds loses its stake; otherwise the higher card wins $1$ after two checks and $2$ after a bet
and a call. Each player knows its own card and the earlier moves. In the tree, the cards are
$0, 1, 2$ for $J, Q, K$; chance deals the pair; the first player's information sets are its card
with false (its first move) or true (after a check and a bet), and the second player's are its card
with true (after a bet) or false (after a check). The actions are true (bet or call) and false
(check or fold). The leaves carry the net gains of the two players, which add up to $0$.

Source: the game of H. W. Kuhn, *A simplified two-person poker*, in H. W. Kuhn and A. W. Tucker
(eds.), *Contributions to the Theory of Games*, Vol. I, Annals of Mathematics Studies 24, Princeton
University Press (1950), 97–103; written here on the game tree with chance, decision and terminal
nodes. -/
noncomputable def kuhnPoker :
    ExtensiveFormGame (Fin 2) (fun _ => Fin 3 × Bool) (fun _ _ => Bool) :=
  .chance (PMF.ofFintype (fun _ : Fin 6 => 6⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))) fun d =>
    let c : Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] d
    let s : ℝ := if c.2 < c.1 then 1 else -1
    .decision 0 (c.1, false) fun bet =>
      if bet then
        .decision 1 (c.2, true) fun call =>
          if call then .terminal ![2 * s, -(2 * s)] else .terminal ![1, -1]
      else
        .decision 1 (c.2, false) fun bet' =>
          if bet' then
            .decision 0 (c.1, true) fun call =>
              if call then .terminal ![2 * s, -(2 * s)] else .terminal ![-1, 1]
          else .terminal ![s, -s]

/-- **The first player's behavior strategy in Kuhn poker with parameter $\alpha$, for
$0 \le \alpha \le 1/3$: bet with $J$ with probability $\alpha$, never with $Q$, with $K$ with
probability $3\alpha$; after a check and a bet, fold with $J$, call with $Q$ with probability
$\alpha + 1/3$, call with $K$.** At each information set, the action true (bet or call) has the
stated probability and the action false (check or fold) the rest.

Source: in substance the optimal strategies of the first player in H. W. Kuhn, *A simplified
two-person poker*, in H. W. Kuhn and A. W. Tucker (eds.), *Contributions to the Theory of Games*,
Vol. I, Annals of Mathematics Studies 24, Princeton University Press (1950), 97–103; written here as
behavior strategies. -/
noncomputable def firstStrategy (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) :
    Fin 3 × Bool → PMF Bool := fun h =>
  let p : ℝ := if h.2 then ![0, α + 1 / 3, 1] h.1 else ![α, 0, 3 * α] h.1
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      rcases h with ⟨c, b⟩
      fin_cases c <;> cases b <;> simp [p] <;> constructor <;> linarith
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- **The second player's behavior strategy in Kuhn poker: after a bet, call with $K$, with $Q$ with
probability $1/3$, fold with $J$; after a check, bet with $K$, with $J$ with probability $1/3$,
check with $Q$.** At each information set, the action true (bet or call) has the stated probability
and the action false (check or fold) the rest.

Source: in substance the optimal strategy of the second player in H. W. Kuhn, *A simplified
two-person poker*, in H. W. Kuhn and A. W. Tucker (eds.), *Contributions to the Theory of Games*,
Vol. I, Annals of Mathematics Studies 24, Princeton University Press (1950), 97–103; written here as
a behavior strategy. -/
noncomputable def secondStrategy : Fin 3 × Bool → PMF Bool := fun h =>
  let p : ℝ := if h.2 then ![0, 1 / 3, 1] h.1 else ![1 / 3, 0, 1] h.1
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      rcases h with ⟨c, b⟩
      fin_cases c <;> cases b <;> simp [p] <;> norm_num
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-! ### The expected payoff, node by node -/

section Value

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [∀ i h, Fintype (A i h)]

-- The expected payoff of behavior play computed from the leaves up.
private noncomputable def value (σ : ∀ i, BehaviorStrategy A i) (i : ι) :
    ExtensiveFormGame ι I A → ℝ
  | .terminal v => v i
  | .chance law next => ∑ a, (law a).toReal * value σ i (next a)
  | .decision j h next => ∑ a, (σ j h a).toReal * value σ i (next a)

private lemma expectedPayoff_eq_value (σ : ∀ i, BehaviorStrategy A i) (i : ι) :
    ∀ t : ExtensiveFormGame ι I A,
      t.expectedPayoff (t.behaviorDistribution σ) i = value σ i t := by
  intro t
  unfold ExtensiveFormGame.expectedPayoff
  simp only [behaviorDistribution_apply]
  induction t with
  | terminal v =>
    change ∑ _l : PUnit, _ = _
    simp [reach, ExtensiveFormGame.leafPayoff, value]
  | chance law next ih =>
    rw [show (∑ l : (ExtensiveFormGame.chance law next).Leaf,
        ((ExtensiveFormGame.chance law next).reach σ l).toReal *
          (ExtensiveFormGame.chance law next).leafPayoff l i) =
        ∑ a, ∑ l : (next a).Leaf, (law a * (next a).reach σ l).toReal *
          (next a).leafPayoff l i from by
      convert Fintype.sum_sigma _ <;> rfl]
    simp only [value, ← ih, ENNReal.toReal_mul, mul_assoc, Finset.mul_sum]
  | decision j h next ih =>
    rw [show (∑ l : (ExtensiveFormGame.decision j h next).Leaf,
        ((ExtensiveFormGame.decision j h next).reach σ l).toReal *
          (ExtensiveFormGame.decision j h next).leafPayoff l i) =
        ∑ a, ∑ l : (next a).Leaf, (σ j h a * (next a).reach σ l).toReal *
          (next a).leafPayoff l i from by
      convert Fintype.sum_sigma _ <;> rfl]
    simp only [value, ← ih, ENNReal.toReal_mul, mul_assoc, Finset.mul_sum]

end Value

/-! ### The expected payoff of Kuhn poker -/

-- The payoff of the first player in one deal, from the probabilities `b` of a bet and `k` of a
-- call of the first player, `f` of a call and `g` of a bet of the second player, and the sign
-- `s` of the showdown.
private def dealValue (b k f g s : ℝ) : ℝ :=
  b * (f * (2 * s) + (1 - f)) + (1 - b) * (g * (k * (2 * s) - (1 - k)) + (1 - g) * s)

private lemma pmf_false (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
  have h : p true + p false = 1 := by
    have := p.tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at this
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
  linarith

private lemma pmf_true_mem (p : PMF Bool) : 0 ≤ (p true).toReal ∧ (p true).toReal ≤ 1 := by
  have h := pmf_false p
  have h0 : 0 ≤ (p false).toReal := ENNReal.toReal_nonneg
  exact ⟨ENNReal.toReal_nonneg, by linarith⟩

-- The expected payoff of the first player as the mean over the six deals.
private lemma value_kuhnPoker
    (σ : ∀ i, BehaviorStrategy (fun (_ : Fin 2) (_ : Fin 3 × Bool) => Bool) i) :
    value σ 0 kuhnPoker = (1 / 6) * (
      dealValue (σ 0 (0, false) true).toReal (σ 0 (0, true) true).toReal
        (σ 1 (1, true) true).toReal (σ 1 (1, false) true).toReal (-1) +
      dealValue (σ 0 (0, false) true).toReal (σ 0 (0, true) true).toReal
        (σ 1 (2, true) true).toReal (σ 1 (2, false) true).toReal (-1) +
      dealValue (σ 0 (1, false) true).toReal (σ 0 (1, true) true).toReal
        (σ 1 (0, true) true).toReal (σ 1 (0, false) true).toReal 1 +
      dealValue (σ 0 (1, false) true).toReal (σ 0 (1, true) true).toReal
        (σ 1 (2, true) true).toReal (σ 1 (2, false) true).toReal (-1) +
      dealValue (σ 0 (2, false) true).toReal (σ 0 (2, true) true).toReal
        (σ 1 (0, true) true).toReal (σ 1 (0, false) true).toReal 1 +
      dealValue (σ 0 (2, false) true).toReal (σ 0 (2, true) true).toReal
        (σ 1 (1, true) true).toReal (σ 1 (1, false) true).toReal 1) := by
  simp [kuhnPoker, value, Fin.sum_univ_six, PMF.ofFintype_apply, pmf_false, dealValue]
  ring

-- The probability of `true` of a choice built from the real probability `p`.
private lemma toReal_ofFintype_true {p : ℝ} (hp : 0 ≤ p) (h : ∑ b : Bool,
    (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1) :
    ((PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) h)
      true).toReal = p := by
  simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal hp]

private lemma firstStrategy_apply {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) (c : Fin 3) (b : Bool) :
    (firstStrategy α h0 h1 (c, b) true).toReal =
      if b then ![0, α + 1 / 3, 1] c else ![α, 0, 3 * α] c := by
  rw [firstStrategy]
  dsimp only
  rw [toReal_ofFintype_true]
  fin_cases c <;> cases b <;> simp <;> linarith

private lemma secondStrategy_apply (c : Fin 3) (b : Bool) :
    (secondStrategy (c, b) true).toReal = if b then ![0, 1 / 3, 1] c else ![1 / 3, 0, 1] c := by
  rw [secondStrategy]
  dsimp only
  rw [toReal_ofFintype_true]
  fin_cases c <;> cases b <;> simp

-- The payoff of the second player is the opposite of that of the first.
private lemma value_one_kuhnPoker
    (σ : ∀ i, BehaviorStrategy (fun (_ : Fin 2) (_ : Fin 3 × Bool) => Bool) i) :
    value σ 1 kuhnPoker = -value σ 0 kuhnPoker := by
  simp [kuhnPoker, value, Fin.sum_univ_six, PMF.ofFintype_apply]
  ring

/-! ### Documented results -/

/-- **In Kuhn poker, each strategy of the first player with parameter $\alpha \in [0, 1/3]$
guarantees it an expected payoff of at least $-1/18$ against every behavior strategy of the second
player, and the second player's strategy holds every behavior strategy of the first player to at
most $-1/18$.** In Kuhn poker each of two players stakes $1$ and receives one of the three cards
$J < Q < K$, the six ordered deals of two different cards being equally likely. The first player
bets $1$ or checks. After a bet the second player calls, betting $1$, or folds; after a check it
bets $1$ or checks, and after a check and a bet the first player calls or folds. A player who folds
loses its stake; otherwise the higher card wins $1$ after two checks and $2$ after a bet and a call.
Each player knows its own card and the earlier moves. For $0 \le \alpha \le 1/3$, the first player's
strategy with parameter $\alpha$ bets with $J$ with probability $\alpha$, never with $Q$ and with
$K$ with probability $3\alpha$; after a check and a bet it folds with $J$, calls with $Q$ with
probability $\alpha + 1/3$ and calls with $K$. The second player's strategy calls a bet with $K$,
with $Q$ with probability $1/3$ and never with $J$; after a check it bets with $K$, with $J$ with
probability $1/3$ and never with $Q$. A behavior strategy chooses, at each information set of its
player, a probability for each action. Then the expected payoff of the first player is at least
$-1/18$ when it plays the strategy with parameter $\alpha$, whatever the second player plays, and at
most $-1/18$ when the second player plays its strategy, whatever the first player plays.

Source: the value $-1/18$ and the strategies are those of H. W. Kuhn, *A simplified two-person
poker*, in H. W. Kuhn and A. W. Tucker (eds.), *Contributions to the Theory of Games*, Vol. I,
Annals of Mathematics Studies 24, Princeton University Press (1950), 97–103. -/
theorem kuhnPoker_guarantees {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) :
    (∀ β : Fin 3 × Bool → PMF Bool, -1 / 18 ≤
      kuhnPoker.expectedPayoff (kuhnPoker.behaviorDistribution ![firstStrategy α h0 h1, β]) 0) ∧
    ∀ β : Fin 3 × Bool → PMF Bool,
      kuhnPoker.expectedPayoff (kuhnPoker.behaviorDistribution ![β, secondStrategy]) 0 ≤
        -1 / 18 := by
  refine ⟨fun β => ?_, fun β => ?_⟩
  · rw [expectedPayoff_eq_value, value_kuhnPoker]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, firstStrategy_apply]
    have m := fun h => pmf_true_mem (β h)
    obtain ⟨f0, f0'⟩ := m (0, true)
    obtain ⟨f2, f2'⟩ := m (2, true)
    obtain ⟨g1, g1'⟩ := m (1, false)
    obtain ⟨g2, g2'⟩ := m (2, false)
    simp only [dealValue]
    norm_num
    nlinarith [mul_nonneg h0 f0, mul_nonneg h0 (sub_nonneg.2 f2'),
      mul_nonneg (sub_nonneg.2 h1) g1, mul_nonneg (by linarith : 0 ≤ α / 6 + 1 / 18)
        (sub_nonneg.2 g2')]
  · rw [expectedPayoff_eq_value, value_kuhnPoker]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, secondStrategy_apply]
    have m := fun h => pmf_true_mem (β h)
    obtain ⟨b0, b0'⟩ := m (0, false)
    obtain ⟨b1, b1'⟩ := m (1, false)
    obtain ⟨b2, b2'⟩ := m (2, false)
    obtain ⟨k0, k0'⟩ := m (0, true)
    obtain ⟨k2, k2'⟩ := m (2, true)
    simp only [dealValue]
    norm_num
    nlinarith [mul_nonneg k0 (sub_nonneg.2 b0'), mul_nonneg (sub_nonneg.2 b2') (sub_nonneg.2 k2')]

/-- **Kuhn poker is a zero-sum game: for every profile of behavior strategies, the expected payoff
of the second player is the opposite of that of the first.** In Kuhn poker each of two players
stakes $1$ and receives one of the three cards $J < Q < K$, the six ordered deals of two different
cards being equally likely. The first player bets $1$ or checks. After a bet the second player
calls, betting $1$, or folds; after a check it bets $1$ or checks, and after a check and a bet the
first player calls or folds. A player who folds loses its stake; otherwise the higher card wins $1$
after two checks and $2$ after a bet and a call. Each player knows its own card and the earlier
moves. A behavior strategy chooses, at each information set of its player, a probability for each
action. Then for every pair of behavior strategies the two expected payoffs add up to $0$.

Source: derived here, for the game of H. W. Kuhn, *A simplified two-person poker*, in H. W. Kuhn and
A. W. Tucker (eds.), *Contributions to the Theory of Games*, Vol. I, Annals of Mathematics Studies
24, Princeton University Press (1950), 97–103. -/
theorem expectedPayoff_kuhnPoker_one
    (σ : ∀ i, BehaviorStrategy (fun (_ : Fin 2) (_ : Fin 3 × Bool) => Bool) i) :
    kuhnPoker.expectedPayoff (kuhnPoker.behaviorDistribution σ) 1 =
      -kuhnPoker.expectedPayoff (kuhnPoker.behaviorDistribution σ) 0 := by
  rw [expectedPayoff_eq_value, expectedPayoff_eq_value, value_one_kuhnPoker]

/-- **In Kuhn poker, for every $\alpha \in [0, 1/3]$, the first player's strategy with parameter
$\alpha$ and the second player's strategy form a Nash equilibrium in behavior strategies, at which
the expected payoff of the first player is $-1/18$.** In Kuhn poker each of two players stakes $1$
and receives one of the three cards $J < Q < K$, the six ordered deals of two different cards being
equally likely. The first player bets $1$ or checks. After a bet the second player calls, betting
$1$, or folds; after a check it bets $1$ or checks, and after a check and a bet the first player
calls or folds. A player who folds loses its stake; otherwise the higher card wins $1$ after two
checks and $2$ after a bet and a call. Each player knows its own card and the earlier moves. For
$0 \le \alpha \le 1/3$, the first player's strategy with parameter $\alpha$ bets with $J$ with
probability $\alpha$, never with $Q$ and with $K$ with probability $3\alpha$; after a check and a
bet it folds with $J$, calls with $Q$ with probability $\alpha + 1/3$ and calls with $K$. The second
player's strategy calls a bet with $K$, with $Q$ with probability $1/3$ and never with $J$; after a
check it bets with $K$, with $J$ with probability $1/3$ and never with $Q$. Then neither player
raises its expected payoff by replacing its strategy alone by another behavior strategy, and the
expected payoff of the first player is $-1/18$.

Source: the equilibrium and the value $-1/18$ are those of H. W. Kuhn, *A simplified two-person
poker*, in H. W. Kuhn and A. W. Tucker (eds.), *Contributions to the Theory of Games*, Vol. I,
Annals of Mathematics Studies 24, Princeton University Press (1950), 97–103. -/
theorem isBehavioralNash_kuhnPoker {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) :
    IsBehavioralNash kuhnPoker ![firstStrategy α h0 h1, secondStrategy] ∧
      kuhnPoker.expectedPayoff
        (kuhnPoker.behaviorDistribution ![firstStrategy α h0 h1, secondStrategy]) 0 = -1 / 18 := by
  obtain ⟨ha, hb⟩ := kuhnPoker_guarantees h0 h1
  have hv := le_antisymm (hb _) (ha _)
  refine ⟨fun i δ => ?_, hv⟩
  fin_cases i
  · have e : Function.update ![firstStrategy α h0 h1, secondStrategy] 0 δ =
        ![δ, secondStrategy] := by
      funext j
      fin_cases j <;> rfl
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e, hv]
    exact hb δ
  · have e : Function.update ![firstStrategy α h0 h1, secondStrategy] 1 δ =
        ![firstStrategy α h0 h1, δ] := by
      funext j
      fin_cases j <;> rfl
    simp only [Fin.mk_one, Fin.isValue]
    rw [e, expectedPayoff_kuhnPoker_one, expectedPayoff_kuhnPoker_one, hv]
    linarith [ha δ]

end MathlibExt.GameTheory.KuhnPoker

end
