/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BestReplyAlternative
public import MathlibExt.GameTheory.Regret
public import MathlibExt.GameTheory.StackelbergCommitment
import MathlibExt.GameTheory.RegretModificationRules
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What a strategic opponent can extract from a learner

How much can a strategic opponent extract from a learner? In a finite game with nonempty
action sets between an optimizer, who plays mixed strategies, and a learner, the optimizer's total
payoff is at most $T$ times its commitment value (Stackelberg value, with ties broken in its
favour) when the learner's swap regret is at most $0$. A fixed commitment with a strict best
response gives the lower bound below in terms of external regret. Against some plays
without external regret it gets more than its commitment value.

* `approxCommitmentPayoffs`: the optimizer's payoffs when it commits to a mixed strategy and the
  learner plays an action that is best up to $\varepsilon$.
* `optimizerTotal`: the weighted total payoff of the optimizer over $T$ rounds, its total expected
  payoff for probability weights.
* `learnerLoss`: the learner's loss vectors, the negatives of its payoffs.
* `optimizerTotal_le_of_swapRegret`: if the learner's swap regret is at most $0$, the optimizer
  gets at most $T$ times every upper bound of the commitment payoffs.
* `exampleOptimizer`, `exampleLearner`, `exampleRow`, `exampleRows`, `exampleCols`: a game with two
  actions for the optimizer and three for the learner, and a periodic play.
* `example_exploits`: in that game the commitment value is $0$, and over $3k$ rounds of the
  periodic play the learner has external regret $0$ and swap regret at least $4k$, while the
  optimizer gets $8k$.
* `optimizerTotal_ge_of_margin`: committing every round to a mixed strategy to which the learner has
  a best response with margin $\delta > 0$ gives the optimizer at least $T$ times its payoff there
  minus $DR/\delta$, provided $D$ bounds its payoff drop from that response to every learner action
  and the learner's external regret is at most $R$.
* `optimizerTotal_le`: the general form with $\varepsilon$: if for every pair of learner actions
  $j,j'$ (possibly equal) the total gain from replacing $j$ by $j'$ is at most $\varepsilon$ times
  the total weight on $j$, the optimizer gets at most $T$ times every upper bound of the payoffs
  with $\varepsilon$-best responses.

**Reading.** In the example, for $k > 0$ the optimizer gets $8/3$ on average over $3k$ rounds
against a sequence of plays with external regret $0$, while its commitment value is $0$; in this
game it gets at most $0$ against every learner whose swap regret is at most $0$ (a test).

The play in the example is a sequence without external regret, not the run of a particular
algorithm.

## References

* Y. Deng, J. Schneider and B. Sivan, *Strategizing against no-regret learners*, Advances in Neural
  Information Processing Systems 32 (2019).
* V. Conitzer and T. Sandholm, *Computing the optimal strategy to commit to*, ACM Conference on
  Electronic Commerce (2006).
-/

@[expose] public section

open Convexity

namespace MathlibExt.GameTheory.CommitmentAgainstLearners

open Finset LemkeHowsonWanted Regret
open BestReplyAlternative (mixedPayoff mixedPayoff_single)

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Commitment payoffs with $\varepsilon$-best responses.** For payoff matrices $A$ of the
optimizer and $B$ of the learner and a real number $\varepsilon$, the set of the optimizer's
payoffs $\sum_i x_i A_{ij}$ over its mixed strategies $x$ and the learner's actions $j$ that are
best against $x$ up to $\varepsilon$: $\sum_i x_i B_{ij'} \le \sum_i x_i B_{ij} + \varepsilon$ for
every action $j'$. For $\varepsilon = 0$ the learner's action is a best response to $x$.

Source: the commitment payoffs of V. Conitzer and T. Sandholm, *Computing the optimal strategy to
commit to*, ACM Conference on Electronic Commerce (2006); written here with best responses up to
$\varepsilon$. -/
def approxCommitmentPayoffs (A B : M → N → ℝ) (ε : ℝ) : Set ℝ :=
  {v | ∃ (x : StdSimplex ℝ M) (j : N),
    (∀ j', mixedPayoff B x j' ≤ mixedPayoff B x j + ε) ∧ mixedPayoff A x j = v}

/-- **Weighted total payoff of the optimizer, equal to its total expected payoff for probability
weights.** For a payoff matrix $A$ of the optimizer, its mixed strategies $x_t$ and the learner's
weights $p_t$ on its actions in the rounds $t < T$, it is $\sum_t \sum_j p_t(j) \sum_i x_t(i)
A_{ij}$.

Source: introduced here as notation. -/
noncomputable def optimizerTotal (A : M → N → ℝ) {T : ℕ} (x : Fin T → StdSimplex ℝ M)
    (p : Fin T → N → ℝ) : ℝ :=
  expectedLoss p fun t j => mixedPayoff A (x t) j

/-- **The learner's loss vectors.** For a payoff matrix $B$ of the learner and the optimizer's
mixed strategies $x_t$, the loss of the action $j$ in the round $t$ is $-\sum_i x_t(i) B_{ij}$, the
negative of the learner's payoff.

Source: introduced here as notation. -/
noncomputable def learnerLoss (B : M → N → ℝ) {T : ℕ} (x : Fin T → StdSimplex ℝ M) :
    Fin T → N → ℝ :=
  fun t j => -mixedPayoff B (x t) j

/-- **If for every pair of learner actions $j,j'$ (possibly equal) the total gain from replacing $j$
by $j'$ is at most $\varepsilon$ times the total weight on $j$, the optimizer gets at most $T$ times
every upper bound of its payoffs with $\varepsilon$-best responses.** Let $A$ and $B$ be the payoff
matrices of the optimizer and of the learner, with finite sets of actions, let $x_t$ be mixed
strategies of the optimizer and $p_t$ weights of the learner, nonnegative with sum $1$, in the
rounds $t < T$, and let $\varepsilon$ and $v$ be real numbers such that $\sum_i x_i A_{ij} \le v$
whenever $j$ is best against $x$ up to $\varepsilon$. If, for all actions $j$ and $j'$ of the
learner,

$$\sum_t p_t(j) \Bigl(\sum_i x_t(i) B_{ij'} - \sum_i x_t(i) B_{ij}\Bigr) \le \varepsilon
\sum_t p_t(j),$$

then $\sum_t \sum_j p_t(j) \sum_i x_t(i) A_{ij} \le T v$.

Source: derived here, with its proof. -/
theorem optimizerTotal_le (A B : M → N → ℝ) {T : ℕ} (x : Fin T → StdSimplex ℝ M)
    (p : Fin T → N → ℝ) (hp : ∀ t, IsSimplex (p t)) {ε v : ℝ}
    (hv : v ∈ upperBounds (approxCommitmentPayoffs A B ε))
    (hgain : ∀ j j', ∑ t, p t j * (mixedPayoff B (x t) j' - mixedPayoff B (x t) j) ≤
      ε * ∑ t, p t j) :
    optimizerTotal A x p ≤ T * v := by
  have hp0 : ∀ t j, 0 ≤ p t j := fun t j => ((isSimplex_iff _).1 (hp t)).1 j
  have hp1 : ∀ t, ∑ j, p t j = 1 := fun t => ((isSimplex_iff _).1 (hp t)).2
  have key : ∀ j, ∑ t, p t j * mixedPayoff A (x t) j ≤ (∑ t, p t j) * v := by
    intro j
    rcases (sum_nonneg fun t _ => hp0 t j : 0 ≤ ∑ t, p t j).eq_or_lt with h0 | hpos
    · have hz : ∀ t, p t j = 0 := fun t =>
        (sum_eq_zero_iff_of_nonneg (fun t _ => hp0 t j)).1 h0.symm t (mem_univ t)
      simp [hz]
    · set n := ∑ t, p t j with hn
      let w : M → ℝ := fun i => (∑ t, p t j * (x t).weights i) / n
      have hw0 : ∀ i, 0 ≤ w i := fun i =>
        div_nonneg (sum_nonneg fun t _ => mul_nonneg (hp0 t j) ((x t).weights_nonneg i)) hpos.le
      have hw1 : ∑ i, w i = 1 := by
        simp only [w, ← sum_div]
        rw [sum_comm]
        simp only [← mul_sum, StdSimplex.total_of_fintype, mul_one]
        exact div_self hpos.ne'
      set xb := StdSimplex.ofWeights w hw0 hw1
      have hcol : ∀ (C : M → N → ℝ) (j' : N),
          mixedPayoff C xb j' = (∑ t, p t j * mixedPayoff C (x t) j') / n := by
        intro C j'
        have h : ∀ i, (∑ t, p t j * (x t).weights i) / n * C i j' =
            ∑ t, p t j * ((x t).weights i * C i j') / n := by
          intro i
          rw [sum_div, sum_mul]
          exact sum_congr rfl fun t _ => by ring
        simp only [mixedPayoff, xb, StdSimplex.ofWeights_weights, w, h]
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun t _ => by rw [mul_sum, sum_div]
      have hmem : mixedPayoff A xb j ∈ approxCommitmentPayoffs A B ε := by
        refine ⟨xb, j, fun j' => ?_, rfl⟩
        rw [hcol, hcol, div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
        have := hgain j j'
        simp only [mul_sub, sum_sub_distrib] at this
        linarith
      have hle := hv hmem
      rw [hcol, div_le_iff₀ hpos] at hle
      linarith
  calc optimizerTotal A x p = ∑ j, ∑ t, p t j * mixedPayoff A (x t) j := by
        rw [optimizerTotal, expectedLoss, sum_comm]
    _ ≤ ∑ j, (∑ t, p t j) * v := sum_le_sum fun j _ => key j
    _ = T * v := by
        rw [← sum_mul, sum_comm]
        simp [hp1]

/-- **Against a learner whose swap regret is at most $0$, the optimizer gets at most $T$ times every
upper bound of its commitment payoffs.** Let $A$ and $B$ be the payoff matrices of the optimizer
and of the learner, with finite sets of actions, the learner's being nonempty, let $x_t$ be mixed
strategies of the optimizer and $p_t$ weights of the learner, nonnegative with sum $1$, in the
rounds $t < T$, and let $v$ be at least every commitment payoff: every $\sum_i x_i A_{ij}$ with $j$
a best response of the learner to the mixed strategy $x$. If the learner's swap regret for the
losses $-\sum_i x_t(i) B_{ij}$ is at most $0$, then
$\sum_t \sum_j p_t(j) \sum_i x_t(i) A_{ij} \le T v$.

Source: in substance, this bound is in Y. Deng, J. Schneider and B. Sivan, *Strategizing against
no-regret learners*, Advances in Neural Information Processing Systems 32 (2019). -/
theorem optimizerTotal_le_of_swapRegret [DecidableEq N] [Nonempty N] (A B : M → N → ℝ) {T : ℕ}
    (x : Fin T → StdSimplex ℝ M) (p : Fin T → N → ℝ) (hp : ∀ t, IsSimplex (p t)) {v : ℝ}
    (hv : v ∈ upperBounds (commitmentPayoffs A B))
    (hswap : swapRegret p (learnerLoss B x) ≤ 0) :
    optimizerTotal A x p ≤ T * v := by
  have hgain : ∀ j j', ∑ t, p t j * (mixedPayoff B (x t) j' - mixedPayoff B (x t) j) ≤
      0 * ∑ t, p t j := by
    intro j j'
    rw [zero_mul]
    have h := le_modificationRegret (id : (N → N) → N → N) p (learnerLoss B x)
      (Function.update id j j')
    rw [modificationRegret_id_eq_swapRegret] at h
    refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) (h.trans hswap)
    simp only [id_eq]
    rw [sum_mul_sub_update]
    simp only [learnerLoss]
    ring
  refine optimizerTotal_le A B x p hp (ε := 0) (fun w hw => hv ?_) hgain
  obtain ⟨y, j, hj, rfl⟩ := hw
  refine ⟨y, j, ?_, ?_⟩
  · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j'
    simpa [mixedPayoff] using hj j'
  · rw [bilinPayoff_single_right]
    rfl

/-- **Committing to a mixed strategy with a best response of margin $\delta > 0$ gives the optimizer
at least $T$ times its payoff there minus $DR/\delta$, provided $D$ bounds its payoff drop from that
response to every learner action and the learner's external regret is at most $R$.** Let $A$ and $B$
be the payoff matrices of the optimizer and of the learner, with finite sets of actions, the
learner's being nonempty, let $x_0$ be a mixed strategy of the optimizer, played in every round $t <
T$, and $p_t$ weights of the learner, nonnegative with sum $1$. Let $b$ be an action of the learner
and $\delta > 0$ with $\sum_i x_0(i) B_{ij} + \delta \le \sum_i x_0(i) B_{ib}$ for every action $j
\ne b$, let $D$ satisfy $\sum_i x_0(i) A_{ib} - \sum_i x_0(i) A_{ij} \le D$ for every action $j$ (so
$D \ge 0$), and let the learner's external regret for the losses $-\sum_i x_0(i) B_{ij}$ be at most
$R$. Then

$$T \sum_i x_0(i) A_{ib} - \frac{D R}{\delta} \le \sum_t \sum_j p_t(j) \sum_i x_0(i) A_{ij}.$$

Source: in substance, this guarantee is in Y. Deng, J. Schneider and B. Sivan, *Strategizing against
no-regret learners*, Advances in Neural Information Processing Systems 32 (2019). Here the loss from
departures from the best response is bounded using the payoff drop $D$ and the margin $\delta$. -/
theorem optimizerTotal_ge_of_margin [Nonempty N] (A B : M → N → ℝ) {T : ℕ}
    (x₀ : StdSimplex ℝ M) (p : Fin T → N → ℝ) (hp : ∀ t, IsSimplex (p t)) {b : N} {δ D R : ℝ}
    (hδ : 0 < δ) (hmargin : ∀ j, j ≠ b → mixedPayoff B x₀ j + δ ≤ mixedPayoff B x₀ b)
    (hD : ∀ j, mixedPayoff A x₀ b - mixedPayoff A x₀ j ≤ D)
    (hR : externalRegret p (learnerLoss B fun _ => x₀) ≤ R) :
    T * mixedPayoff A x₀ b - D * R / δ ≤ optimizerTotal A (fun _ => x₀) p := by
  classical
  have hp0 : ∀ t j, 0 ≤ p t j := fun t j => ((isSimplex_iff _).1 (hp t)).1 j
  have hp1 : ∀ t, ∑ j, p t j = 1 := fun t => ((isSimplex_iff _).1 (hp t)).2
  have hD0 : 0 ≤ D := by linarith [hD b]
  -- The learner's regret against the action `b`.
  have hext : ∑ t, ∑ j, p t j * (mixedPayoff B x₀ b - mixedPayoff B x₀ j) ≤ R := by
    have h := inf'_le (cumulativeLoss (learnerLoss (T := T) B fun _ => x₀)) (mem_univ b)
    have e : ∑ t, ∑ j, p t j * (mixedPayoff B x₀ b - mixedPayoff B x₀ j) =
        expectedLoss p (learnerLoss B fun _ => x₀) -
          cumulativeLoss (learnerLoss (T := T) B fun _ => x₀) b := by
      simp only [expectedLoss, cumulativeLoss, learnerLoss, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, mul_neg, sum_neg_distrib]
      ring
    simp only [externalRegret] at hR
    linarith
  -- In each round the learner's expected shortfall is at least `δ * (1 - p t b)`.
  have hstep : ∀ t, δ * (1 - p t b) ≤ ∑ j, p t j * (mixedPayoff B x₀ b - mixedPayoff B x₀ j) := by
    intro t
    have e : δ * (1 - p t b) = ∑ j, p t j * (δ - if j = b then δ else 0) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, mul_ite, mul_zero, sum_ite_eq',
        mem_univ, ite_true]
      ring
    rw [e]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 t j)
    by_cases hj : j = b
    · subst hj
      simp
    · simp only [hj, ite_false, sub_zero]
      linarith [hmargin j hj]
  have hq : δ * ∑ t, (1 - p t b) ≤ R := by
    rw [mul_sum]
    exact (sum_le_sum fun t _ => hstep t).trans hext
  have hq' : ∑ t, (1 - p t b) ≤ R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  -- Each such round costs the optimizer at most `D`.
  have hopt : ∀ t, mixedPayoff A x₀ b - D * (1 - p t b) ≤ ∑ j, p t j * mixedPayoff A x₀ j := by
    intro t
    have e1 : ∑ j, p t j * mixedPayoff A x₀ j =
        mixedPayoff A x₀ b - ∑ j, p t j * (mixedPayoff A x₀ b - mixedPayoff A x₀ j) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
      ring
    have e2 : D * (1 - p t b) = ∑ j, p t j * (D - if j = b then D else 0) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, mul_ite, mul_zero, sum_ite_eq',
        mem_univ, ite_true]
      ring
    have hle : ∑ j, p t j * (mixedPayoff A x₀ b - mixedPayoff A x₀ j) ≤
        ∑ j, p t j * (D - if j = b then D else 0) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 t j)
      by_cases hj : j = b
      · subst hj
        simp
      · simp only [hj, ite_false, sub_zero]
        exact hD j
    linarith
  calc (T : ℝ) * mixedPayoff A x₀ b - D * R / δ
      ≤ T * mixedPayoff A x₀ b - D * ∑ t, (1 - p t b) := by
        rw [mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hq' hD0]
    _ = ∑ t, (mixedPayoff A x₀ b - D * (1 - p t b)) := by
        simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
    _ ≤ optimizerTotal A (fun _ => x₀) p := sum_le_sum fun t _ => hopt t

/-- **The optimizer's payoffs in the example.** The matrix with rows $(0, 0, 0)$ and $(0, 4, 0)$:
the optimizer gets $4$ when it plays its second action and the learner its second action, and $0$
otherwise.

Source: introduced here as notation. -/
def exampleOptimizer : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 4, 0]]

/-- **The learner's payoffs in the example.** The matrix with rows $(4, 2, 0)$ and $(1, 1, 3)$.

Source: introduced here as notation. -/
def exampleLearner : Fin 2 → Fin 3 → ℝ := ![![4, 2, 0], ![1, 1, 3]]

/-- **The optimizer's action in the round $t$ of the example.** The first action when $t$ is a
multiple of $3$, and the second action otherwise.

Source: introduced here as notation. -/
def exampleRow (t : ℕ) : Fin 2 := if t % 3 = 0 then 0 else 1

/-- **The optimizer's play in the example.** In the round $t$, the pure strategy of the action
that is the first when $t$ is a multiple of $3$ and the second otherwise.

Source: introduced here as notation. -/
noncomputable def exampleRows (T : ℕ) : Fin T → StdSimplex ℝ (Fin 2) :=
  fun t => StdSimplex.single (exampleRow t)

/-- **The learner's play in the example.** In the round $t$, the weight $1$ on the learner's
action with the same index as the optimizer's (the first when $t$ is a multiple of $3$, the second
otherwise) and $0$ on the others.

Source: introduced here as notation. -/
def exampleCols (T : ℕ) : Fin T → Fin 3 → ℝ :=
  fun t j => if j = Fin.castSucc (exampleRow t) then 1 else 0

/-! ### The example -/

-- A sum over `3k` rounds of a quantity with period `3`.
private theorem sum_fin_three_mul (k : ℕ) (g : ℕ → ℝ) (hg : ∀ t, g t = g (t % 3)) :
    ∑ t : Fin (3 * k), g t = k * (g 0 + g 1 + g 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => g t) (3 * k)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : g (3 * k) = g 0 := by rw [hg]; congr 1; omega
    have h1 : g (3 * k + 1) = g 1 := by rw [hg]; congr 1; omega
    have h2 : g (3 * k + 2) = g 2 := by rw [hg]; congr 1; omega
    rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, h0, h1, h2]
    push_cast
    ring

private theorem exampleRow_mod (t : ℕ) : exampleRow t = exampleRow (t % 3) := by
  simp [exampleRow]

private theorem exampleCols_mul (T : ℕ) (t : Fin T) (f : Fin 3 → ℝ) :
    ∑ j, exampleCols T t j * f j = f (Fin.castSucc (exampleRow t)) := by
  simp [exampleCols]


/-- **Against a sequence of plays without external regret, the optimizer gets $8k$ in $3k$ rounds of
a game whose commitment value is $0$.** Let the optimizer have the payoffs with rows $(0, 0, 0)$ and
$(0, 4, 0)$ and the learner the payoffs with rows $(4, 2, 0)$ and $(1, 1, 3)$, and let them play, in
the rounds $t < 3k$, the first actions when $t$ is a multiple of $3$ and the second actions
otherwise. Then:

1. the greatest commitment payoff of the optimizer is $0$;
2. the learner's weights are nonnegative with sum $1$;
3. the learner's external regret for the losses $-\sum_i x_t(i) B_{ij}$ is $0$;
4. its swap regret is at least $4k$;
5. the optimizer's total payoff is $8k$.

The play is a sequence without external regret, not the run of a particular algorithm.

Source: in substance, that an optimizer can get more than its commitment value against some learners
without external regret is in Y. Deng, J. Schneider and B. Sivan, *Strategizing against no-regret
learners*, Advances in Neural Information Processing Systems 32 (2019). Derived here: this game and
this play, with the proof. -/
theorem example_exploits (k : ℕ) :
    IsGreatest (commitmentPayoffs exampleOptimizer exampleLearner) 0 ∧
    (∀ t, IsSimplex (exampleCols (3 * k) t)) ∧
    externalRegret (exampleCols (3 * k)) (learnerLoss exampleLearner (exampleRows (3 * k))) = 0 ∧
    4 * k ≤ swapRegret (exampleCols (3 * k)) (learnerLoss exampleLearner (exampleRows (3 * k))) ∧
    optimizerTotal exampleOptimizer (exampleRows (3 * k)) (exampleCols (3 * k)) = 8 * k := by
  have hsimp : ∀ t, IsSimplex (exampleCols (3 * k) t) := by
    intro t
    rw [isSimplex_iff]
    refine ⟨fun j => by simp only [exampleCols]; split_ifs <;> norm_num, ?_⟩
    simp [exampleCols]
  -- Sums over the rounds of a function of the row played.
  have hsum : ∀ f : Fin 2 → ℝ, ∑ t : Fin (3 * k), f (exampleRow t) = k * (f 0 + 2 * f 1) := by
    intro f
    rw [sum_fin_three_mul k (fun t => f (exampleRow t)) (fun t => by rw [exampleRow_mod])]
    simp only [show exampleRow 0 = 0 from rfl, show exampleRow 1 = 1 from rfl,
      show exampleRow 2 = 1 from rfl]
    ring
  have hexp : expectedLoss (exampleCols (3 * k))
      (learnerLoss exampleLearner (exampleRows (3 * k))) = -6 * k := by
    simp only [expectedLoss, learnerLoss, exampleRows, exampleCols_mul, mixedPayoff_single]
    rw [hsum (fun r => -exampleLearner r (Fin.castSucc r))]
    simp [exampleLearner]
    ring
  have hcum : ∀ j, cumulativeLoss (learnerLoss exampleLearner (exampleRows (3 * k))) j =
      -k * (exampleLearner 0 j + 2 * exampleLearner 1 j) := by
    intro j
    simp only [cumulativeLoss, learnerLoss, exampleRows, mixedPayoff_single]
    rw [hsum (fun r => -exampleLearner r j)]
    ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hinf : univ.inf' univ_nonempty
      (cumulativeLoss (learnerLoss exampleLearner (exampleRows (3 * k)))) = -6 * k := by
    apply le_antisymm
    · refine inf'_le_of_le _ (mem_univ 0) (le_of_eq ?_)
      rw [hcum]
      simp [exampleLearner]
      ring
    · refine le_inf' _ _ fun j _ => ?_
      rw [hcum]
      fin_cases j <;> simp [exampleLearner] <;> nlinarith
  refine ⟨⟨⟨StdSimplex.single 0, 0, ?_, ?_⟩, ?_⟩, hsimp, ?_, ?_, ?_⟩
  · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j'
    change mixedPayoff exampleLearner (StdSimplex.single 0) j' ≤
      mixedPayoff exampleLearner (StdSimplex.single 0) 0
    rw [mixedPayoff_single, mixedPayoff_single]
    fin_cases j' <;> norm_num [exampleLearner]
  · rw [bilinPayoff_single_right]
    change mixedPayoff exampleOptimizer (StdSimplex.single 0) 0 = 0
    rw [mixedPayoff_single]
    simp [exampleOptimizer]
  · rintro v ⟨x, j, hj, rfl⟩
    simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hx0 := x.weights_nonneg 0
    have hx1 := x.weights_nonneg 1
    have hx := x.total_of_fintype
    rw [Fin.sum_univ_two] at hx
    rw [bilinPayoff_single_right]
    fin_cases j
    · simp [exampleOptimizer, Fin.sum_univ_two]
    · have h0 := hj 0
      have h2 := hj 2
      simp [exampleLearner, Fin.sum_univ_two] at h0 h2
      linarith
    · simp [exampleOptimizer, Fin.sum_univ_two]
  · rw [externalRegret, hexp, hinf]
    ring
  · let δ : Fin 3 → Fin 3 := fun a => if a = 1 then 2 else a
    have hle := inf'_le (fun δ : Fin 3 → Fin 3 => ∑ t, ∑ a, exampleCols (3 * k) t a *
      learnerLoss exampleLearner (exampleRows (3 * k)) t (δ a)) (mem_univ δ)
    have hval : ∑ t, ∑ a, exampleCols (3 * k) t a *
        learnerLoss exampleLearner (exampleRows (3 * k)) t (δ a) = -10 * k := by
      simp only [learnerLoss, exampleRows, mixedPayoff_single]
      simp only [exampleCols_mul (3 * k) _ (fun a => -exampleLearner _ (δ a))]
      rw [hsum (fun r => -exampleLearner r (δ (Fin.castSucc r)))]
      simp [exampleLearner, δ]
      ring
    rw [hval] at hle
    rw [swapRegret, hexp]
    linarith
  · simp only [optimizerTotal, expectedLoss, exampleRows, exampleCols_mul, mixedPayoff_single]
    rw [hsum (fun r => exampleOptimizer r (Fin.castSucc r))]
    simp [exampleOptimizer]
    ring

end MathlibExt.GameTheory.CommitmentAgainstLearners
