/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoordinationEquilibriumCount
public import MathlibExt.GameTheory.FictitiousPlay.EmpiricalLimit
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.StackelbergCommitment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fictitious play when both players receive the same payoff

Zero-sum games are solved by fictitious play (Robinson, 1951) and Shapley's game is not (Shapley,
1964): what when both players receive the same payoff? Here every limit point of the pair of
empirical frequencies of the plays is a Nash equilibrium; nothing is said of the plays themselves.

**Setting.** In a finite two-player game both players receive $u(i, j)$ when row $i$ and
column $j$ are played. In a run of fictitious play, the row player starts with a prior
distribution on the columns and a prior count $m_r > 0$, the column player with a prior
distribution $p_0$ on the rows and a prior count $m_c > 0$, and in every round each player
chooses a pure best reply to its belief, with ties broken arbitrarily. After $t$ rounds the
column player's belief about the rows is $p_t(i) = (m_c p_0(i) + c_t(i))/(m_c + t)$, where
$c_t(i)$ is the number of the rounds $0, \dots, t - 1$ in which row $i$ was played, and
$c_t(i)/t$ is the empirical frequency of row $i$; the row player's belief $q_t$ about the
columns and the frequencies of the columns are defined in the same way. The Nash gap of a pair
of weight vectors $(x, y)$ is $\max_i \sum_j u(i, j) y(j) + \max_j \sum_i x(i) u(i, j) - 2 \sum_i
\sum_j x(i) u(i, j) y(j)$.

* `frequency`, `belief`, `nashGap`: empirical frequencies, beliefs and the Nash gap.
* `pay_belief_succ`: from one round to the next, the common payoff $U_t$ of the beliefs rises by
  the two players' gains from deviating against the beliefs, weighted by $m_r + t$ and
  $m_c + t$, plus $u(i_t, j_t) - U_t$ for the actions $(i_t, j_t)$ of round $t$, all divided by
  $(m_c + t + 1)(m_r + t + 1)$.
* `sum_nashGap_belief_le`: for payoffs in $[a, b]$, the Nash gaps $g_t$ of the beliefs satisfy
  $\sum_{t < n} \min(m_c + t, m_r + t)\, g_t / ((m_c + t + 1)(m_r + t + 1)) \le 3(b - a)$ for
  every $n$.
* `tendsto_nashGap_frequency`: the Nash gap of the empirical frequencies tends to $0$, and every
  limit point of the pair of empirical frequencies is a Nash equilibrium.
* `tendsto_nashGap_frequency_of_potential`: the same for a two-player game with an exact
  potential $\Phi$, with the Nash gap of $\Phi$.
* `evenOdd`, `alternatingRun`,
  `alternatingRun_never_coordinates`: in the $2 \times 2$ coordination game, a run in which the
  players never coordinate, although their empirical frequencies tend to the mixed equilibrium,
  which has payoff $1/2$.

**Reading.** When both players receive the same payoff, the Nash gap of the empirical
frequencies of fictitious play tends to $0$, and along every subsequence on which the
frequencies converge, the limit is a Nash equilibrium. The plays themselves need not
coordinate: in the coordination game the two players can choose different actions in every
round, so that both receive $0$ in every round, while their frequencies tend to the mixed
equilibrium, which has payoff $1/2$.

## References

* D. Monderer and L. S. Shapley, *Fictitious Play Property for Games with Identical Interests*,
  Journal of Economic Theory 68 (1996).
* D. Monderer and L. S. Shapley, *Potential Games*, Games and Economic Behavior 14 (1996).
* G. W. Brown, *Iterative Solution of Games by Fictitious Play*, in T. C. Koopmans (ed.), *Activity
  Analysis of Production and Allocation*, Wiley (1951).
* J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951), 296–301.
* L. S. Shapley, *Some Topics in Two-Person Games*, Advances in Game Theory, Annals of Mathematics
  Studies 52 (1964).
* D. Fudenberg and D. K. Levine, *The Theory of Learning in Games*, MIT Press (1998).
-/

@[expose] public section

open Finset Filter Topology Convexity MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExt.GameTheory.FictitiousPlay

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Empirical frequency.** For a sequence of actions $a_0, a_1, \dots$, a round $t \in \mathbb{N}$
and an action $i$, the fraction $c_t(i)/t$ of the rounds $0, \dots, t - 1$ in which $a_s = i$,
where $c_t(i)$ is the number of these rounds; it is $0$ for $t = 0$, by the convention $x/0 = 0$.

Source: introduced here as notation. -/
noncomputable def frequency (act : ℕ → I) (t : ℕ) (i : I) : ℝ :=
  (#{s ∈ range t | act s = i} : ℝ) / t

/-- **Belief of fictitious play.** For a prior distribution $p_0$ on the actions, a prior count $m$,
a sequence of actions $a_0, a_1, \dots$ and a round $t \in \mathbb{N}$, the weight
$$\frac{m\, p_0(i) + c_t(i)}{m + t}$$
of an action $i$, where $c_t(i)$ is the number of the rounds $0, \dots, t - 1$ in which $a_s = i$;
it is $0$ when $m + t = 0$, by the convention $x/0 = 0$.

Source: the belief of fictitious play of G. W. Brown, *Iterative Solution of Games by Fictitious
Play*, in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Wiley (1951);
written here with a prior distribution and a prior count. -/
noncomputable def belief (p : StdSimplex ℝ I) (mass : ℝ) (act : ℕ → I) (t : ℕ) (i : I) : ℝ :=
  (mass * p.weights i + #{s ∈ range t | act s = i}) / (mass + t)

/-- **Nash gap.** For a payoff $u(i, j)$ of both players on nonempty finite sets of rows and
columns and real weights $x(i)$ on the rows and $y(j)$ on the columns, the number
$$\max_i \sum_j u(i, j)\, y(j) + \max_j \sum_i x(i)\, u(i, j) - 2 \sum_i \sum_j x(i)\, u(i, j)\,
y(j);$$
for mixed strategies $x$ and $y$, it is the sum of the gains of the row player and of the column
player from their best pure deviations, when both receive $u$.

Source: introduced here as notation. -/
noncomputable def nashGap [Nonempty I] [Nonempty J] (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    ℝ :=
  univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) +
    univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) - 2 * ∑ i, ∑ j, x i * u i j * y j

-- The payoff of two weight vectors; for mixed strategies it is the expected payoff.
private noncomputable def pay (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * u i j * y j

-- The Nash gap in terms of the payoff of two weight vectors.
omit [DecidableEq I] [DecidableEq J] in
private theorem nashGap_eq [Nonempty I] [Nonempty J] (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    nashGap u x y = univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) +
      univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) - 2 * pay u x y := rfl

/-! ### Counts and beliefs -/

-- The counts of one more round.
omit [Fintype I] in
private theorem card_filter_range_succ (act : ℕ → I) (t : ℕ) (i : I) :
    (#{s ∈ range (t + 1) | act s = i} : ℝ) =
      #{s ∈ range t | act s = i} + if act t = i then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
    push_cast
    ring
  · simp

-- The counts sum to the number of rounds.
private theorem sum_card_filter_range (act : ℕ → I) (t : ℕ) :
    ∑ i, (#{s ∈ range t | act s = i} : ℝ) = t := by
  have h := card_eq_sum_card_fiberwise (f := act) (s := range t) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_range] at h
  exact_mod_cast h.symm

-- A sum along the plays is a sum against the counts.
private theorem sum_range_comp (act : ℕ → I) (v : I → ℝ) (t : ℕ) :
    ∑ s ∈ range t, v (act s) = ∑ i, (#{s ∈ range t | act s = i} : ℝ) * v i := by
  rw [← sum_fiberwise (range t) act fun s => v (act s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]

-- Beliefs are nonnegative.
omit [Fintype I] in
private theorem belief_nonneg (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass) (act : ℕ → I)
    (t : ℕ) (i : I) : 0 ≤ belief p mass act t i :=
  div_nonneg (add_nonneg (mul_nonneg hm.le (p.weights_nonneg i)) (by positivity)) (by positivity)

-- Beliefs sum to one.
private theorem sum_belief (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass) (act : ℕ → I)
    (t : ℕ) : ∑ i, belief p mass act t i = 1 := by
  have hpos : (0 : ℝ) < mass + t := by positivity
  simp only [belief, ← sum_div, sum_add_distrib, ← mul_sum, p.total_of_fintype,
    sum_card_filter_range, mul_one]
  exact div_self hpos.ne'

-- The belief after one more round.
omit [Fintype I] in
private theorem belief_succ (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass) (act : ℕ → I)
    (t : ℕ) (i : I) :
    belief p mass act (t + 1) i =
      ((mass + t) * belief p mass act t i + if act t = i then 1 else 0) / (mass + (t + 1)) := by
  have hpos : (0 : ℝ) < mass + t := by positivity
  simp only [belief, card_filter_range_succ]
  push_cast
  rw [mul_div_cancel₀ _ hpos.ne', add_assoc]

-- The score of an action is the belief-weighted payoff, times the mass plus the rounds.
omit [Fintype I] [DecidableEq I] in
private theorem score_eq (u : I → J → ℝ) (p : StdSimplex ℝ J) {mass : ℝ} (hm : 0 < mass)
    (obs : ℕ → J) (t : ℕ) (i : I) :
    score u p mass obs t i = (mass + t) * ∑ j, u i j * belief p mass obs t j := by
  have hpos : (0 : ℝ) < mass + t := by positivity
  simp only [score, belief, sum_range_comp obs (u i), mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  field_simp

/-! ### One round of the run -/

section Run

variable [Nonempty I] [Nonempty J] {u : I → J → ℝ} (r : Run u u)

-- The row is a best reply to the row player's belief.
omit [Nonempty I] [Nonempty J] [DecidableEq I] in
private theorem row_best_belief (t : ℕ) (i : I) :
    ∑ j, u i j * belief r.priorRow r.massRow r.col t j ≤
      ∑ j, u (r.row t) j * belief r.priorRow r.massRow r.col t j := by
  have h := r.row_best t i
  rw [score_eq u r.priorRow r.massRow_pos, score_eq u r.priorRow r.massRow_pos] at h
  have hpos : (0 : ℝ) < r.massRow + t := by linarith [r.massRow_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
  exact le_of_mul_le_mul_left h hpos

-- The column is a best reply to the column player's belief.
omit [Nonempty I] [Nonempty J] [DecidableEq J] in
private theorem col_best_belief (t : ℕ) (j : J) :
    ∑ i, belief r.priorCol r.massCol r.row t i * u i j ≤
      ∑ i, belief r.priorCol r.massCol r.row t i * u i (r.col t) := by
  have h := r.col_best t j
  rw [score_eq (Function.swap u) r.priorCol r.massCol_pos,
    score_eq (Function.swap u) r.priorCol r.massCol_pos] at h
  have hpos : (0 : ℝ) < r.massCol + t := by linarith [r.massCol_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
  have h' := le_of_mul_le_mul_left h hpos
  simpa only [Function.swap, mul_comm] using h'

-- The largest payoff against the row player's belief is that of the row played.
omit [Nonempty J] [DecidableEq I] in
private theorem sup_row (t : ℕ) :
    univ.sup' univ_nonempty (fun i => ∑ j, u i j * belief r.priorRow r.massRow r.col t j) =
      ∑ j, u (r.row t) j * belief r.priorRow r.massRow r.col t j :=
  le_antisymm (sup'_le _ _ fun i _ => row_best_belief r t i) (le_sup' (fun i =>
    ∑ j, u i j * belief r.priorRow r.massRow r.col t j) (mem_univ _))

-- The largest payoff against the column player's belief is that of the column played.
omit [Nonempty I] [DecidableEq J] in
private theorem sup_col (t : ℕ) :
    univ.sup' univ_nonempty (fun j => ∑ i, belief r.priorCol r.massCol r.row t i * u i j) =
      ∑ i, belief r.priorCol r.massCol r.row t i * u i (r.col t) :=
  le_antisymm (sup'_le _ _ fun j _ => col_best_belief r t j) (le_sup' (fun j =>
    ∑ i, belief r.priorCol r.massCol r.row t i * u i j) (mem_univ _))

-- The payoff of the beliefs after one more round, without normalization.
omit [Nonempty I] [Nonempty J] in
private theorem pay_belief_succ_mul (t : ℕ) :
    (r.massCol + (t + 1)) * (r.massRow + (t + 1)) *
        pay u (belief r.priorCol r.massCol r.row (t + 1))
          (belief r.priorRow r.massRow r.col (t + 1)) =
      (r.massCol + t) * (r.massRow + t) *
          pay u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t) +
        (r.massCol + t) * ∑ i, belief r.priorCol r.massCol r.row t i * u i (r.col t) +
        (r.massRow + t) * ∑ j, u (r.row t) j * belief r.priorRow r.massRow r.col t j +
        u (r.row t) (r.col t) := by
  set P := belief r.priorCol r.massCol r.row t with hP
  set Q := belief r.priorRow r.massRow r.col t with hQ
  set α : ℝ := r.massCol + t with hα
  set β : ℝ := r.massRow + t with hβ
  have hα1 : (0 : ℝ) < r.massCol + (t + 1) := by
    linarith [r.massCol_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
  have hβ1 : (0 : ℝ) < r.massRow + (t + 1) := by
    linarith [r.massRow_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
  have hP1 : belief r.priorCol r.massCol r.row (t + 1) =
      fun i => (α * P i + if r.row t = i then 1 else 0) / (r.massCol + (t + 1)) :=
    funext fun i => belief_succ _ r.massCol_pos _ t i
  have hQ1 : belief r.priorRow r.massRow r.col (t + 1) =
      fun j => (β * Q j + if r.col t = j then 1 else 0) / (r.massRow + (t + 1)) :=
    funext fun j => belief_succ _ r.massRow_pos _ t j
  rw [hP1, hQ1]
  unfold pay
  rw [mul_sum]
  have key : ∀ i j, (r.massCol + (t + 1)) * (r.massRow + (t + 1)) *
      ((α * P i + if r.row t = i then 1 else 0) / (r.massCol + (t + 1)) * u i j *
        ((β * Q j + if r.col t = j then 1 else 0) / (r.massRow + (t + 1)))) =
      α * β * (P i * u i j * Q j) + α * (P i * u i j * if r.col t = j then 1 else 0) +
        β * ((if r.row t = i then 1 else 0) * u i j * Q j) +
        (if r.row t = i then 1 else 0) * u i j * (if r.col t = j then 1 else 0) := by
    intro i j
    field_simp
    ring
  simp only [mul_sum, key, sum_add_distrib]
  have h3 : ∑ i, ∑ j, β * ((if r.row t = i then 1 else 0) * u i j * Q j) =
      β * ∑ j, u (r.row t) j * Q j := by
    simp only [← mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [h3]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte, ← mul_sum]

-- The change of the payoff of the beliefs over one round, in terms of the payoff of weights.
private theorem pay_belief_succ_aux (t : ℕ) :
    (r.massCol + (t + 1)) * (r.massRow + (t + 1)) *
        (pay u (belief r.priorCol r.massCol r.row (t + 1))
            (belief r.priorRow r.massRow r.col (t + 1)) -
          pay u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t)) =
      (r.massRow + t) * (univ.sup' univ_nonempty
          (fun i => ∑ j, u i j * belief r.priorRow r.massRow r.col t j) -
          pay u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t)) +
        (r.massCol + t) * (univ.sup' univ_nonempty
          (fun j => ∑ i, belief r.priorCol r.massCol r.row t i * u i j) -
          pay u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t)) +
        (u (r.row t) (r.col t) -
          pay u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t)) := by
  rw [mul_sub, pay_belief_succ_mul, sup_row, sup_col]
  ring

/-- **In fictitious play with positive prior counts in a finite game where both players receive the
same payoff, from one round to the next the common payoff of the beliefs rises by the two players'
weighted gains from deviating, up to a term $O(1/t^2)$.** In a finite game in which both
players receive $u(i, j)$, consider a run of fictitious play: the row player starts with a prior
distribution on the columns and a prior count $m_r > 0$, the column player with a prior distribution
on the rows and a prior count $m_c > 0$, and in every round each player chooses an action with the
largest payoff against the weights given by the prior count times the prior distribution plus the
counts of the opponent's earlier actions, with ties broken arbitrarily. For $t \in \mathbb{N}$ let
$p_t$ be the column player's belief about the rows and $q_t$ the row player's belief about the
columns after $t$ rounds, $U_t = \sum_i \sum_j p_t(i)\, u(i, j)\, q_t(j)$,
$M_t = \max_i \sum_j u(i, j)\, q_t(j)$, $N_t = \max_j \sum_i p_t(i)\, u(i, j)$, and $(i_t, j_t)$ the
actions of round $t$. Then
$$(m_c + t + 1)(m_r + t + 1)(U_{t+1} - U_t) = (m_r + t)(M_t - U_t) + (m_c + t)(N_t - U_t) +
u(i_t, j_t) - U_t.$$

Source: in substance, the expansion of the common payoff of the beliefs over one round is a step of
the proof of D. Monderer and L. S. Shapley, *Fictitious Play Property for Games with Identical
Interests*, Journal of Economic Theory 68 (1996), there for empirical frequencies without prior
counts. Derived here: this exact identity, with prior counts and arbitrary ties, with its proof. -/
theorem pay_belief_succ (t : ℕ) :
    let p := belief r.priorCol r.massCol r.row
    let q := belief r.priorRow r.massRow r.col
    let U := fun s => ∑ i, ∑ j, p s i * u i j * q s j
    (r.massCol + (t + 1)) * (r.massRow + (t + 1)) * (U (t + 1) - U t) =
      (r.massRow + t) * (univ.sup' univ_nonempty (fun i => ∑ j, u i j * q t j) - U t) +
        (r.massCol + t) * (univ.sup' univ_nonempty (fun j => ∑ i, p t i * u i j) - U t) +
        (u (r.row t) (r.col t) - U t) :=
  pay_belief_succ_aux r t

end Run

/-! ### Payoffs of laws -/

-- The payoff of two laws as an average of the payoffs of the rows.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_eq_sum_row (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    pay u x y = ∑ i, x i * ∑ j, u i j * y j := by
  simp only [pay, mul_sum, mul_assoc]

-- The payoff of two laws as an average of the payoffs of the columns.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_eq_sum_col (u : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    pay u x y = ∑ j, y j * ∑ i, x i * u i j := by
  rw [pay, sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

-- An average lies below the largest value.
private theorem sum_mul_le_sup' {K : Type*} [Fintype K] [Nonempty K] {w : K → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (f : K → ℝ) :
    ∑ k, w k * f k ≤ univ.sup' univ_nonempty f :=
  calc ∑ k, w k * f k ≤ ∑ k, w k * univ.sup' univ_nonempty f :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_sup' f (mem_univ k)) (hw0 k)
    _ = univ.sup' univ_nonempty f := by rw [← sum_mul, hw1, one_mul]

-- An average of values in an interval lies in the interval.
private theorem sum_mul_mem_Icc {K : Type*} [Fintype K] {w : K → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) {f : K → ℝ} {a b : ℝ} (hf : ∀ k, a ≤ f k ∧ f k ≤ b) :
    a ≤ ∑ k, w k * f k ∧ ∑ k, w k * f k ≤ b := by
  constructor
  · calc a = ∑ k, w k * a := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k).1 (hw0 k)
  · calc ∑ k, w k * f k ≤ ∑ k, w k * b :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k).2 (hw0 k)
      _ = b := by rw [← sum_mul, hw1, one_mul]

-- The payoff of two laws lies between the smallest and the largest payoff.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_mem_Icc {u : I → J → ℝ} {x : I → ℝ} {y : J → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1) {a b : ℝ}
    (hu : ∀ i j, a ≤ u i j ∧ u i j ≤ b) : a ≤ pay u x y ∧ pay u x y ≤ b := by
  rw [pay_eq_sum_row]
  refine sum_mul_mem_Icc hx0 hx1 fun i => ?_
  simp only [mul_comm (u i _)]
  exact sum_mul_mem_Icc hy0 hy1 fun j => hu i j

-- The two gains from deviating are nonnegative for laws.
omit [DecidableEq I] [DecidableEq J] in
private theorem pay_le_sup' [Nonempty I] [Nonempty J] (u : I → J → ℝ) {x : I → ℝ} {y : J → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1) :
    pay u x y ≤ univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) ∧
      pay u x y ≤ univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) :=
  ⟨by rw [pay_eq_sum_row]; exact sum_mul_le_sup' hx0 hx1 _,
    by rw [pay_eq_sum_col]; exact sum_mul_le_sup' hy0 hy1 _⟩

-- The sum of the inverse squares, from Mathlib's bound on an interval.
private theorem sum_inv_sq_le (n : ℕ) : ∑ t ∈ range n, 1 / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  have e : Ioo 0 (n + 1) = (range n).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext i
    simp only [mem_Ioo, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ => ⟨i - 1, by omega, by omega⟩, fun ⟨a, h1, h2⟩ => by omega⟩
  rw [e, sum_map] at h
  simpa using h

section Run

variable [Nonempty I] [Nonempty J] {u : I → J → ℝ} (r : Run u u)

/-- **In fictitious play with positive prior counts in a finite game where both players receive the
same payoff in $[a, b]$, the weighted Nash gaps of the beliefs sum to at most $3(b - a)$ over every
number of rounds.** In a finite game in which both players receive $u(i, j) \in [a, b]$, consider a
run of fictitious play: the row player starts with a prior distribution on the columns and a prior
count $m_r > 0$, the column player with a prior distribution on the rows and a prior count
$m_c > 0$, and in every round each player chooses an action with the largest payoff against the
weights given by the prior count times the prior distribution plus the counts of the opponent's
earlier actions, with ties broken arbitrarily. For $t \in \mathbb{N}$ let $p_t$ and $q_t$ be the
beliefs of the column and row players after $t$ rounds and $g_t$ the Nash gap
$$g_t = \max_i \sum_j u(i, j) q_t(j) + \max_j \sum_i p_t(i) u(i, j) -
2 \sum_i \sum_j p_t(i) u(i, j) q_t(j).$$
Then for every $n \in \mathbb{N}$,
$$\sum_{t < n} \frac{\min(m_c + t, m_r + t)\, g_t}{(m_c + t + 1)(m_r + t + 1)} \le 3(b - a).$$

Source: in substance, that the two players' gains from deviating, weighted by the inverse of the
number of rounds, have a bounded sum is a step of the proof of D. Monderer and L. S. Shapley,
*Fictitious Play Property for Games with Identical Interests*, Journal of Economic Theory 68 (1996).
Derived here: this bound, with prior counts and the constant $3(b - a)$, with its proof. -/
theorem sum_nashGap_belief_le {a b : ℝ} (hu : ∀ i j, a ≤ u i j ∧ u i j ≤ b) (n : ℕ) :
    ∑ t ∈ range n, min (r.massCol + t) (r.massRow + t) *
        nashGap u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t) /
        ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) ≤ 3 * (b - a) := by
  set P := belief r.priorCol r.massCol r.row with hP
  set Q := belief r.priorRow r.massRow r.col with hQ
  have hP0 := belief_nonneg r.priorCol r.massCol_pos r.row
  have hP1 := sum_belief r.priorCol r.massCol_pos r.row
  have hQ0 := belief_nonneg r.priorRow r.massRow_pos r.col
  have hQ1 := sum_belief r.priorRow r.massRow_pos r.col
  have hU : ∀ t, a ≤ pay u (P t) (Q t) ∧ pay u (P t) (Q t) ≤ b :=
    fun t => pay_mem_Icc (hP0 t) (hP1 t) (hQ0 t) (hQ1 t) hu
  have hstep : ∀ t : ℕ, min (r.massCol + t) (r.massRow + t) * nashGap u (P t) (Q t) /
      ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) ≤
      pay u (P (t + 1)) (Q (t + 1)) - pay u (P t) (Q t) + (b - a) / ((t : ℝ) + 1) ^ 2 := by
    intro t
    have hα1 : (0 : ℝ) < r.massCol + (t + 1) := by
      linarith [r.massCol_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
    have hβ1 : (0 : ℝ) < r.massRow + (t + 1) := by
      linarith [r.massRow_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)]
    have hD : (0 : ℝ) < (r.massCol + (t + 1)) * (r.massRow + (t + 1)) := mul_pos hα1 hβ1
    have hid := pay_belief_succ_aux r t
    obtain ⟨h1, h2⟩ := pay_le_sup' u (hP0 t) (hP1 t) (hQ0 t) (hQ1 t)
    set M1 := univ.sup' univ_nonempty (fun i => ∑ j, u i j * Q t j)
    set M2 := univ.sup' univ_nonempty (fun j => ∑ i, P t i * u i j)
    have hgap : nashGap u (P t) (Q t) = (M1 - pay u (P t) (Q t)) + (M2 - pay u (P t) (Q t)) := by
      simp only [nashGap_eq, M1, M2]
      ring
    have hmin : min (r.massCol + t) (r.massRow + t) * nashGap u (P t) (Q t) ≤
        (r.massRow + t) * (M1 - pay u (P t) (Q t)) +
          (r.massCol + t) * (M2 - pay u (P t) (Q t)) := by
      have e1 : 0 ≤ M1 - pay u (P t) (Q t) := by linarith
      have e2 : 0 ≤ M2 - pay u (P t) (Q t) := by linarith
      rw [hgap, mul_add]
      have f1 := mul_le_mul_of_nonneg_right (min_le_right (r.massCol + t) (r.massRow + t)) e1
      have f2 := mul_le_mul_of_nonneg_right (min_le_left (r.massCol + t) (r.massRow + t)) e2
      linarith
    have hxy : pay u (P t) (Q t) - u (r.row t) (r.col t) ≤ b - a := by
      linarith [(hU t).2, (hu (r.row t) (r.col t)).1]
    have hsq : ((t : ℝ) + 1) ^ 2 ≤ (r.massCol + (t + 1)) * (r.massRow + (t + 1)) := by
      nlinarith [r.massCol_pos, r.massRow_pos]
    have hba : 0 ≤ b - a := by linarith [(hU t).1, (hU t).2]
    rw [div_le_iff₀ hD]
    have hfrac : (b - a) / ((t : ℝ) + 1) ^ 2 * ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) ≥
        b - a := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq hba
    nlinarith
  calc _ ≤ ∑ t ∈ range n, (pay u (P (t + 1)) (Q (t + 1)) - pay u (P t) (Q t) +
        (b - a) / ((t : ℝ) + 1) ^ 2) := sum_le_sum fun t _ => hstep t
    _ = pay u (P n) (Q n) - pay u (P 0) (Q 0) + (b - a) * ∑ t ∈ range n, 1 / ((t : ℝ) + 1) ^ 2 := by
        rw [sum_add_distrib, sum_range_sub (fun t => pay u (P t) (Q t)), mul_sum]
        congr 1
        exact sum_congr rfl fun t _ => by ring
    _ ≤ (b - a) + (b - a) * 2 := by
        have hba : 0 ≤ b - a := by linarith [(hU 0).1, (hU 0).2]
        have h1 : pay u (P n) (Q n) - pay u (P 0) (Q 0) ≤ b - a := by linarith [(hU n).2, (hU 0).1]
        have h2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) hba
        linarith
    _ = 3 * (b - a) := by ring

end Run

/-! ### The gap moves slowly -/

-- Two finite suprema differ by at most a bound on the differences of the values.
private theorem abs_sup'_sub_sup'_le {K : Type*} [Fintype K] [Nonempty K] {f g : K → ℝ} {ε : ℝ}
    (h : ∀ k, |f k - g k| ≤ ε) :
    |univ.sup' univ_nonempty f - univ.sup' univ_nonempty g| ≤ ε := by
  rw [abs_le]
  constructor
  · have : univ.sup' univ_nonempty g ≤ univ.sup' univ_nonempty f + ε :=
      sup'_le _ _ fun k _ => by
        linarith [(abs_le.1 (h k)).1, le_sup' f (mem_univ k)]
    linarith
  · have : univ.sup' univ_nonempty f ≤ univ.sup' univ_nonempty g + ε :=
      sup'_le _ _ fun k _ => by
        linarith [(abs_le.1 (h k)).2, le_sup' g (mem_univ k)]
    linarith

-- A weighted sum of small differences.
private theorem abs_sum_mul_sub_le {K : Type*} [Fintype K] (c : K → ℝ) {y y' : K → ℝ} :
    |∑ k, c k * y k - ∑ k, c k * y' k| ≤ (∑ k, |c k|) * ∑ k, |y k - y' k| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k => |y k - y' k|) (fun k _ => abs_nonneg _) (mem_univ k))
    (abs_nonneg _)

-- The gap is Lipschitz for bounded arguments.
omit [DecidableEq I] [DecidableEq J] in
private theorem abs_nashGap_sub_le [Nonempty I] [Nonempty J] (u : I → J → ℝ) {x x' : I → ℝ}
    {y y' : J → ℝ} (hy : ∀ j, |y j| ≤ 1) (hx' : ∀ i, |x' i| ≤ 1) :
    |nashGap u x y - nashGap u x' y'| ≤
      3 * (∑ i, ∑ j, |u i j|) * ((∑ i, |x i - x' i|) + ∑ j, |y j - y' j|) := by
  set C := ∑ i, ∑ j, |u i j| with hC
  set Dx := ∑ i, |x i - x' i|
  set Dy := ∑ j, |y j - y' j|
  have hDx : 0 ≤ Dx := sum_nonneg fun _ _ => abs_nonneg _
  have hDy : 0 ≤ Dy := sum_nonneg fun _ _ => abs_nonneg _
  have hrow : ∀ i, ∑ j, |u i j| ≤ C := fun i =>
    single_le_sum (f := fun i => ∑ j, |u i j|) (fun i _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i)
  have hcol : ∀ j, ∑ i, |u i j| ≤ C := fun j => by
    rw [hC, sum_comm]
    exact single_le_sum (f := fun j => ∑ i, |u i j|) (fun j _ => sum_nonneg fun _ _ =>
      abs_nonneg _) (mem_univ j)
  have h1 : |univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) -
      univ.sup' univ_nonempty (fun i => ∑ j, u i j * y' j)| ≤ C * Dy :=
    abs_sup'_sub_sup'_le fun i => (abs_sum_mul_sub_le (u i)).trans
      (mul_le_mul_of_nonneg_right (hrow i) hDy)
  have h2 : |univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) -
      univ.sup' univ_nonempty (fun j => ∑ i, x' i * u i j)| ≤ C * Dx := by
    refine abs_sup'_sub_sup'_le fun j => ?_
    simp only [mul_comm (x _), mul_comm (x' _)]
    exact (abs_sum_mul_sub_le (fun i => u i j)).trans (mul_le_mul_of_nonneg_right (hcol j) hDx)
  have h3 : |pay u x y - pay u x' y'| ≤ C * Dx + C * Dy := by
    have e : pay u x y - pay u x' y' =
        ∑ i, ∑ j, ((x i - x' i) * u i j * y j + x' i * u i j * (y j - y' j)) := by
      simp only [pay, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]
    have hb : ∀ i j, |(x i - x' i) * u i j * y j + x' i * u i j * (y j - y' j)| ≤
        Dx * |u i j| + |u i j| * Dy := by
      intro i j
      have hxi : |x i - x' i| ≤ Dx :=
        single_le_sum (f := fun i => |x i - x' i|) (fun _ _ => abs_nonneg _) (mem_univ i)
      have hyj : |y j - y' j| ≤ Dy :=
        single_le_sum (f := fun j => |y j - y' j|) (fun _ _ => abs_nonneg _) (mem_univ j)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hyj1 := hy j
      have hxi1 := hx' i
      have k1 : |x i - x' i| * |u i j| * |y j| ≤ Dx * |u i j| * 1 := by gcongr
      have k2 : |x' i| * |u i j| * |y j - y' j| ≤ 1 * |u i j| * Dy := by gcongr
      linarith
    calc |∑ i, ∑ j, ((x i - x' i) * u i j * y j + x' i * u i j * (y j - y' j))|
        ≤ ∑ i, ∑ j, (Dx * |u i j| + |u i j| * Dy) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hb i j))
      _ = C * Dx + C * Dy := by
          simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hC]
          ring
  have e : nashGap u x y - nashGap u x' y' =
      (univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) -
        univ.sup' univ_nonempty (fun i => ∑ j, u i j * y' j)) +
      (univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) -
        univ.sup' univ_nonempty (fun j => ∑ i, x' i * u i j)) -
      2 * (pay u x y - pay u x' y') := by
    simp only [nashGap_eq]
    ring
  rw [e]
  calc _ ≤ |univ.sup' univ_nonempty (fun i => ∑ j, u i j * y j) -
        univ.sup' univ_nonempty (fun i => ∑ j, u i j * y' j)| +
      |univ.sup' univ_nonempty (fun j => ∑ i, x i * u i j) -
        univ.sup' univ_nonempty (fun j => ∑ i, x' i * u i j)| +
      2 * |pay u x y - pay u x' y'| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
        gcongr
        exact abs_add_le _ _
    _ ≤ C * Dy + C * Dx + 2 * (C * Dx + C * Dy) := by gcongr
    _ = 3 * C * (Dx + Dy) := by ring

/-! ### A slowly decreasing sequence with a convergent weighted sum tends to zero -/

-- If `b ≥ 0`, the partial sums of `b t / (t + 1)` are bounded and `b` decreases by at most
-- `L / (t + 1)` from `t` to `t + 1`, then `b t → 0`.
private theorem tendsto_zero_of_sum_div_le {b : ℕ → ℝ} {B L : ℝ} (hb0 : ∀ t, 0 ≤ b t)
    (hL : 0 ≤ L) (hsum : ∀ n, ∑ t ∈ range n, b t / (t + 1) ≤ B)
    (hstep : ∀ t, b t - L / (t + 1) ≤ b (t + 1)) : Tendsto b atTop (𝓝 0) := by
  have hf0 : ∀ t, 0 ≤ b t / (t + 1) := fun t => div_nonneg (hb0 t) (by positivity)
  have hsm : Summable fun t => b t / (t + 1) := summable_of_sum_range_le hf0 hsum
  -- Along `k` steps from `t`, `b` loses at most `L k / (t + 1)`.
  have hiter : ∀ t k : ℕ, b t - L * k / (t + 1) ≤ b (t + k) := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (t + k)
      have h2 : L / ((↑(t + k) : ℝ) + 1) ≤ L / ((t : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hL (by positivity)
        push_cast
        linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      rw [← add_assoc]
      push_cast at h1 h2 ⊢
      have : L * (k + 1) / (t + 1) = L * k / (t + 1) + L / (t + 1) := by ring
      linarith
  have htail := tendsto_sum_nat_add fun t => b t / (t + 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * L + 2 + ε) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hLδ : L * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη : 0 < δ * ε / 6 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail _ hη
  refine ⟨max N 1, fun t ht => ?_⟩
  have htN : N ≤ t := le_of_max_le_left ht
  have ht1 : 1 ≤ t := le_of_max_le_right ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 t)]
  by_contra hbt
  push Not at hbt
  set k := ⌊δ * t⌋₊ with hk
  have hkle : (k : ℝ) ≤ δ * t := Nat.floor_le (by positivity)
  have hklt : δ * t < k + 1 := Nat.lt_floor_add_one _
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  -- On the window `t, …, t + k`, `b ≥ b t / 2`.
  have hwin : ∀ j ∈ range (k + 1), b t / 2 / (2 * t + 1) ≤ b (t + j) / ((t + j : ℕ) + 1) := by
    intro j hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 := hiter t j
    have h2 : L * j / (t + 1) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : L * j ≤ L * (δ * t) := mul_le_mul_of_nonneg_left (hjk.trans hkle) hL
      nlinarith [hLδ]
    have hb2 : b t / 2 ≤ b (t + j) := by linarith
    have hden : ((t + j : ℕ) : ℝ) + 1 ≤ 2 * t + 1 := by
      push_cast
      have : (j : ℝ) ≤ t := by linarith [hjk.trans hkle, mul_le_of_le_one_left htpos.le hδ1]
      linarith
    have hpos' : (0 : ℝ) < ((t + j : ℕ) : ℝ) + 1 := by positivity
    calc b t / 2 / (2 * t + 1) ≤ b (t + j) / (2 * t + 1) := by gcongr
      _ ≤ b (t + j) / ((t + j : ℕ) + 1) :=
        div_le_div_of_nonneg_left (hb0 _) hpos' hden
  have hsumwin : ∑ j ∈ range (k + 1), b (t + j) / ((t + j : ℕ) + 1) ≤
      ∑' j, b (j + t) / ((j + t : ℕ) + 1) := by
    have hsm' : Summable fun j => b (j + t) / ((j + t : ℕ) + 1) :=
      (summable_nat_add_iff t).2 hsm
    calc _ = ∑ j ∈ range (k + 1), b (j + t) / ((j + t : ℕ) + 1) :=
          sum_congr rfl fun j _ => by rw [add_comm t j]
      _ ≤ _ := Summable.sum_le_tsum _ (fun j _ => div_nonneg (hb0 _) (by positivity)) hsm'
  have hlow : δ * ε / 6 ≤ ∑ j ∈ range (k + 1), b (t + j) / ((t + j : ℕ) + 1) := by
    calc δ * ε / 6 ≤ (k + 1) * (b t / 2 / (2 * t + 1)) := by
          have e : (k + 1) * (b t / 2 / (2 * t + 1)) = (k + 1) * b t / (2 * (2 * t + 1)) := by
            field_simp
          rw [e, le_div_iff₀ (by positivity)]
          have h1 : δ * t ≤ k + 1 := hklt.le
          have h4 := mul_le_mul h1 hbt hε.le (by positivity)
          have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
          have h3 : 2 * (2 * (t : ℝ) + 1) ≤ 6 * t := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ δ * ε)]
      _ = ∑ j ∈ range (k + 1), b t / 2 / (2 * t + 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := sum_le_sum hwin
  have hN' := hN t htN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j => div_nonneg (hb0 _)
    (by positivity))] at hN'
  push_cast at hlow hN' hsumwin
  linarith

/-! ### Beliefs and frequencies move slowly -/

-- Beliefs lie in `[-1, 1]`.
omit [Fintype I] in
private theorem abs_belief_le [Finite I] (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass)
    (act : ℕ → I) (t : ℕ) (i : I) : |belief p mass act t i| ≤ 1 := by
  have := Fintype.ofFinite I
  rw [abs_of_nonneg (belief_nonneg p hm act t i), ← sum_belief p hm act t]
  exact single_le_sum (f := fun i => belief p mass act t i)
    (fun i _ => belief_nonneg p hm act t i) (mem_univ i)

-- Frequencies lie in `[0, 1]`.
omit [Fintype I] in
private theorem frequency_mem_Icc (act : ℕ → I) (t : ℕ) (i : I) :
    0 ≤ frequency act t i ∧ frequency act t i ≤ 1 := by
  refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [frequency]
  · rw [frequency, div_le_one (by exact_mod_cast ht)]
    have : #{s ∈ range t | act s = i} ≤ t := (card_filter_le _ _).trans (card_range t).le
    exact_mod_cast this

-- One round moves a belief by at most `2 / (t + 1)` in total.
private theorem sum_abs_belief_succ_sub_le (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass)
    (act : ℕ → I) (t : ℕ) :
    ∑ i, |belief p mass act (t + 1) i - belief p mass act t i| ≤ 2 / ((t : ℝ) + 1) := by
  have hpos : (0 : ℝ) < mass + (t + 1) := by positivity
  have e : ∀ i, belief p mass act (t + 1) i - belief p mass act t i =
      ((if act t = i then 1 else 0) - belief p mass act t i) / (mass + (t + 1)) := by
    intro i
    rw [belief_succ p hm act t i]
    field_simp
    ring
  simp only [e, abs_div, abs_of_pos hpos, ← sum_div]
  have h2 : ∑ i, |(if act t = i then (1 : ℝ) else 0) - belief p mass act t i| ≤ 2 := by
    calc _ ≤ ∑ i, ((if act t = i then (1 : ℝ) else 0) + belief p mass act t i) :=
          sum_le_sum fun i _ => by
            have h0 := belief_nonneg p hm act t i
            have h1 : (0 : ℝ) ≤ if act t = i then 1 else 0 := by split_ifs <;> norm_num
            rw [abs_le]
            constructor <;> linarith
      _ = 2 := by
          rw [sum_add_distrib, sum_belief p hm act t, sum_ite_eq]
          simp only [mem_univ, ↓reduceIte]
          norm_num
  calc _ ≤ 2 / (mass + (t + 1)) := by gcongr
    _ ≤ 2 / ((t : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith

-- A frequency and a belief differ by at most `2 mass / (mass + t)` in total.
private theorem sum_abs_frequency_sub_belief_le (p : StdSimplex ℝ I) {mass : ℝ} (hm : 0 < mass)
    (act : ℕ → I) (t : ℕ) :
    ∑ i, |frequency act t i - belief p mass act t i| ≤ 2 * mass / (mass + t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [frequency, belief, range_zero, filter_empty, card_empty, Nat.cast_zero,
      div_zero, add_zero, zero_sub, abs_neg]
    rw [mul_div_assoc, div_self hm.ne']
    calc ∑ i, |mass * p.weights i / mass| = ∑ i, p.weights i := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_div_cancel_left₀ _ hm.ne', abs_of_nonneg (p.weights_nonneg i)]
      _ = 1 := p.total_of_fintype
      _ ≤ 2 * 1 := by norm_num
  · have htr : (0 : ℝ) < t := by exact_mod_cast ht
    have hpos : (0 : ℝ) < mass + t := by positivity
    have e : ∀ i, frequency act t i - belief p mass act t i =
        mass * ((#{s ∈ range t | act s = i} : ℝ) - t * p.weights i) / (t * (mass + t)) := by
      intro i
      simp only [frequency, belief]
      field_simp
      ring
    simp only [e, abs_div, abs_mul, abs_of_pos hm, abs_of_pos (mul_pos htr hpos), ← sum_div,
      ← mul_sum]
    have h2 : ∑ i, |(#{s ∈ range t | act s = i} : ℝ) - t * p.weights i| ≤ 2 * t := by
      calc _ ≤ ∑ i, ((#{s ∈ range t | act s = i} : ℝ) + t * p.weights i) :=
            sum_le_sum fun i _ => by
              have h0 : 0 ≤ (t : ℝ) * p.weights i := mul_nonneg htr.le (p.weights_nonneg i)
              have h1 : (0 : ℝ) ≤ #{s ∈ range t | act s = i} := by positivity
              rw [abs_le]
              constructor <;> linarith
        _ = 2 * t := by
            rw [sum_add_distrib, sum_card_filter_range, ← mul_sum, p.total_of_fintype]
            ring
    rw [div_le_div_iff₀ (mul_pos htr hpos) hpos]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm.le) hpos.le
    nlinarith

/-! ### The gap of the beliefs and of the frequencies tends to zero -/

-- A pair of mixed strategies with gap at most `0` is a Nash equilibrium.
omit [DecidableEq I] [DecidableEq J] in
private theorem isBimatrixNash_of_nashGap_le [Nonempty I] [Nonempty J] (u : I → J → ℝ)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (h : nashGap u x.weights y.weights ≤ 0) :
    IsBimatrixNash u u x y := by
  obtain ⟨h1, h2⟩ := pay_le_sup' u x.weights_nonneg x.total_of_fintype y.weights_nonneg
    y.total_of_fintype
  have hU : bilinPayoff u x y = pay u x.weights y.weights := rfl
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e : bilinPayoff u (StdSimplex.single i) y = ∑ j, u i j * y.weights j := by
      classical
      simp [bilinPayoff_eq_left, StdSimplex.weights_single, Finsupp.single_apply]
    rw [e, hU]
    have := le_sup' (fun i => ∑ j, u i j * y.weights j) (mem_univ i)
    simp only [nashGap_eq] at h
    linarith
  · rw [bilinPayoff_single_right, hU]
    have := le_sup' (fun j => ∑ i, x.weights i * u i j) (mem_univ j)
    simp only [nashGap_eq] at h
    linarith

-- A limit point of the frequencies has gap at most `0` when the gap of the frequencies tends to
-- `0`.
omit [DecidableEq I] [DecidableEq J] in
private theorem nashGap_le_of_clusterPt [Nonempty I] [Nonempty J] (u : I → J → ℝ)
    {f : ℕ → I → ℝ} {g : ℕ → J → ℝ} (hf : ∀ t i, |f t i| ≤ 1)
    (hlim : Tendsto (fun t => nashGap u (f t) (g t)) atTop (𝓝 0)) (x : StdSimplex ℝ I)
    (y : StdSimplex ℝ J) (hxy : ∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |f t i - x.weights i| < ε) ∧
      ∀ j, |g t j - y.weights j| < ε) : nashGap u x.weights y.weights ≤ 0 := by
  set C := ∑ i, ∑ j, |u i j|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hy : ∀ j, |y.weights j| ≤ 1 := fun j => by
    rw [abs_of_nonneg (y.weights_nonneg j), ← y.total_of_fintype]
    exact single_le_sum (f := fun j => y.weights j) (fun j _ => y.weights_nonneg j) (mem_univ j)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set n : ℝ := Fintype.card I + Fintype.card J
  set ε := η / (2 * (3 * C * n + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (η / 2) (by positivity)
  obtain ⟨t, htN, hx, hy'⟩ := hxy ε hεpos N
  have h1 := abs_nashGap_sub_le u (x := x.weights) (y := y.weights) (x' := f t) (y' := g t) hy
    (hf t)
  have hD : (∑ i, |x.weights i - f t i|) + ∑ j, |y.weights j - g t j| ≤ n * ε := by
    have a1 : ∑ i, |x.weights i - f t i| ≤ ∑ _i : I, ε :=
      sum_le_sum fun i _ => by rw [abs_sub_comm]; exact (hx i).le
    have a2 : ∑ j, |y.weights j - g t j| ≤ ∑ _j : J, ε :=
      sum_le_sum fun j _ => by rw [abs_sub_comm]; exact (hy' j).le
    simp only [sum_const, card_univ, nsmul_eq_mul] at a1 a2
    simp only [n]
    linarith
  have h2 := hN t htN
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : 3 * C * (n * ε) ≤ η / 2 := by
    rw [hε]
    have : 0 ≤ 3 * C * n := by positivity
    rw [show 3 * C * (n * (η / (2 * (3 * C * n + 1)))) = (3 * C * n) / (3 * C * n + 1) * (η / 2)
      by field_simp]
    have : (3 * C * n) / (3 * C * n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h4 : 3 * C * ((∑ i, |x.weights i - f t i|) + ∑ j, |y.weights j - g t j|) ≤
      3 * C * (n * ε) := by gcongr
  have := (abs_le.1 h1).2
  have := (abs_lt.1 h2).2
  linarith

section Run

variable [Nonempty I] [Nonempty J] {u : I → J → ℝ} (r : Run u u)

-- The gap of the beliefs is nonnegative.
private theorem nashGap_belief_nonneg (t : ℕ) :
    0 ≤ nashGap u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t) := by
  obtain ⟨h1, h2⟩ := pay_le_sup' u (belief_nonneg r.priorCol r.massCol_pos r.row t)
    (sum_belief r.priorCol r.massCol_pos r.row t) (belief_nonneg r.priorRow r.massRow_pos r.col t)
    (sum_belief r.priorRow r.massRow_pos r.col t)
  simp only [nashGap_eq]
  linarith

-- The gap of the beliefs tends to `0`.
private theorem tendsto_nashGap_belief :
    Tendsto (fun t => nashGap u (belief r.priorCol r.massCol r.row t)
      (belief r.priorRow r.massRow r.col t)) atTop (𝓝 0) := by
  set P := belief r.priorCol r.massCol r.row
  set Q := belief r.priorRow r.massRow r.col
  set g := fun t => nashGap u (P t) (Q t) with hg
  set C := ∑ i, ∑ j, |u i j|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hu : ∀ i j, -C ≤ u i j ∧ u i j ≤ C := by
    intro i j
    have h := single_le_sum (f := fun i => ∑ j, |u i j|)
      (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    have h' := single_le_sum (f := fun j => |u i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    exact abs_le.1 (h'.trans h)
  set M := r.massCol + r.massRow
  have hM : 0 ≤ M := by linarith [r.massCol_pos, r.massRow_pos]
  set K := 2 * (1 + M) ^ 2
  have hK : 0 < K := by positivity
  have hg0 : ∀ t, 0 ≤ g t := nashGap_belief_nonneg r
  refine tendsto_zero_of_sum_div_le (B := g 0 + K * (3 * (C - -C))) (L := 12 * C) hg0
    (by positivity) (fun n => ?_) (fun t => ?_)
  · have hterm : ∀ t ∈ range n, g t / ((t : ℝ) + 1) ≤ (if t = 0 then g 0 else 0) +
        K * (min (r.massCol + t) (r.massRow + t) * g t /
          ((r.massCol + (t + 1)) * (r.massRow + (t + 1)))) := by
      intro t _
      have hD : 0 < (r.massCol + (t + 1)) * (r.massRow + (t + 1)) := by
        have := r.massCol_pos
        have := r.massRow_pos
        positivity
      have hw : 0 ≤ K * (min (r.massCol + t) (r.massRow + t) * g t /
          ((r.massCol + (t + 1)) * (r.massRow + (t + 1)))) := by
        have : 0 ≤ min (r.massCol + t) (r.massRow + t) :=
          le_min (by linarith [r.massCol_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)])
            (by linarith [r.massRow_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)])
        have := hg0 t
        positivity
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp only [Nat.cast_zero, zero_add, div_one, ↓reduceIte]
        linarith
      · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
        simp only [Nat.pos_iff_ne_zero.1 ht, ↓reduceIte, zero_add]
        have hmin : (t : ℝ) ≤ min (r.massCol + t) (r.massRow + t) :=
          le_min (by linarith [r.massCol_pos]) (by linarith [r.massRow_pos])
        have hDle : (r.massCol + (t + 1)) * (r.massRow + (t + 1)) ≤ K * t * (t + 1) := by
          have e1 : r.massCol + (t + 1) ≤ (1 + M) * (t + 1) := by nlinarith [r.massRow_pos]
          have e2 : r.massRow + (t + 1) ≤ (1 + M) * (t + 1) := by nlinarith [r.massCol_pos]
          have e3 : (t : ℝ) + 1 ≤ 2 * t := by linarith
          calc _ ≤ ((1 + M) * (t + 1)) * ((1 + M) * (t + 1)) :=
                mul_le_mul e1 e2 (by linarith [r.massRow_pos, (t.cast_nonneg : (0 : ℝ) ≤ t)])
                  (by positivity)
            _ = (1 + M) ^ 2 * (t + 1) * (t + 1) := by ring
            _ ≤ (1 + M) ^ 2 * (2 * t) * (t + 1) := by gcongr
            _ = K * t * (t + 1) := by ring
        have htpos : (0 : ℝ) < t := by linarith
        calc g t / ((t : ℝ) + 1) = K * (t * g t) / (K * t * (t + 1)) := by
              field_simp
          _ ≤ K * (t * g t) / ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) :=
              div_le_div_of_nonneg_left (by have := hg0 t; positivity) hD hDle
          _ ≤ K * (min (r.massCol + t) (r.massRow + t) * g t) /
              ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) := by
              gcongr
              exact hg0 t
          _ = K * (min (r.massCol + t) (r.massRow + t) * g t /
              ((r.massCol + (t + 1)) * (r.massRow + (t + 1)))) := by ring
    calc _ ≤ ∑ t ∈ range n, ((if t = 0 then g 0 else 0) +
          K * (min (r.massCol + t) (r.massRow + t) * g t /
            ((r.massCol + (t + 1)) * (r.massRow + (t + 1))))) := sum_le_sum hterm
      _ = (∑ t ∈ range n, if t = 0 then g 0 else 0) +
          K * ∑ t ∈ range n, min (r.massCol + t) (r.massRow + t) * g t /
            ((r.massCol + (t + 1)) * (r.massRow + (t + 1))) := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ g 0 + K * (3 * (C - -C)) := by
          have e : (∑ t ∈ range n, if t = 0 then g 0 else 0) ≤ g 0 := by
            rw [sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact hg0 0
          have := sum_nashGap_belief_le r hu n
          have := mul_le_mul_of_nonneg_left this hK.le
          linarith
  · have h1 := abs_nashGap_sub_le u (x := P (t + 1)) (y := Q (t + 1)) (x' := P t) (y' := Q t)
      (abs_belief_le r.priorRow r.massRow_pos r.col (t + 1))
      (abs_belief_le r.priorCol r.massCol_pos r.row t)
    have h2 := sum_abs_belief_succ_sub_le r.priorCol r.massCol_pos r.row t
    have h3 := sum_abs_belief_succ_sub_le r.priorRow r.massRow_pos r.col t
    have h4 : 3 * C * ((∑ i, |P (t + 1) i - P t i|) + ∑ j, |Q (t + 1) j - Q t j|) ≤
        3 * C * (2 / ((t : ℝ) + 1) + 2 / ((t : ℝ) + 1)) := by gcongr
    have h5 : 3 * C * (2 / ((t : ℝ) + 1) + 2 / ((t : ℝ) + 1)) = 12 * C / (t + 1) := by ring
    have := (abs_le.1 h1).1
    simp only [hg]
    linarith

/-- **In fictitious play with positive prior counts in a finite game where both players receive the
same payoff, the Nash gap of the empirical frequencies tends to $0$, and every limit point of the
pair of empirical frequencies is a Nash equilibrium.** In a finite game in which both players
receive $u(i, j)$, consider a run of fictitious play: the row player starts with a prior
distribution on the columns and a prior count $m_r > 0$, the column player with a prior distribution
on the rows and a prior count $m_c > 0$, and in every round each player chooses an action with the
largest payoff against the weights given by the prior count times the prior distribution plus the
counts of the opponent's earlier actions, with ties broken arbitrarily. For $t \in \mathbb{N}$ let
$x_t(i)$ be the fraction of the rounds $0, \dots, t - 1$ in which row $i$ is played and $y_t(j)$ the
fraction in which column $j$ is played; both are $0$ for $t = 0$, by the convention $x/0 = 0$. Then:

1. $\max_i \sum_j u(i, j) y_t(j) + \max_j \sum_i x_t(i) u(i, j) - 2 \sum_i \sum_j x_t(i) u(i, j)
   y_t(j) \to 0$ as $t \to \infty$ (with a single row or column, the maximum is the payoff of that
   row or column);
2. every pair $(x, y)$ of mixed strategies such that, for every $\varepsilon > 0$ and every
   $N \in \mathbb{N}$, some $t \ge N$ has $|x_t(i) - x(i)| < \varepsilon$ for every row $i$ and
   $|y_t(j) - y(j)| < \varepsilon$ for every column $j$ is a Nash equilibrium of the game in which
   both players receive $u$.

Both statements are about the empirical frequencies; nothing is said on the plays themselves.

Source: in substance, D. Monderer and L. S. Shapley, *Fictitious Play Property for Games with
Identical Interests*, Journal of Economic Theory 68 (1996). Derived here: this form, with prior
counts and arbitrary ties, with its proof. -/
theorem tendsto_nashGap_frequency :
    Tendsto (fun t => nashGap u (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) ∧
    ∀ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J),
      (∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |frequency r.row t i - x.weights i| < ε) ∧
        ∀ j, |frequency r.col t j - y.weights j| < ε) →
      IsBimatrixNash u u x y := by
  have hlim : Tendsto (fun t => nashGap u (frequency r.row t) (frequency r.col t)) atTop
      (𝓝 0) := by
    set C := ∑ i, ∑ j, |u i j|
    have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have hbound : ∀ t : ℕ, |nashGap u (frequency r.row t) (frequency r.col t)| ≤
        nashGap u (belief r.priorCol r.massCol r.row t) (belief r.priorRow r.massRow r.col t) +
          3 * C * (2 * r.massCol / (r.massCol + t) + 2 * r.massRow / (r.massRow + t)) := by
      intro t
      have h1 := abs_nashGap_sub_le u (x := frequency r.row t) (y := frequency r.col t)
        (x' := belief r.priorCol r.massCol r.row t) (y' := belief r.priorRow r.massRow r.col t)
        (fun j => by rw [abs_le]; constructor <;> linarith [frequency_mem_Icc r.col t j])
        (abs_belief_le r.priorCol r.massCol_pos r.row t)
      have h2 := sum_abs_frequency_sub_belief_le r.priorCol r.massCol_pos r.row t
      have h3 := sum_abs_frequency_sub_belief_le r.priorRow r.massRow_pos r.col t
      have h4 : 3 * C * ((∑ i, |frequency r.row t i - belief r.priorCol r.massCol r.row t i|) +
          ∑ j, |frequency r.col t j - belief r.priorRow r.massRow r.col t j|) ≤
          3 * C * (2 * r.massCol / (r.massCol + t) + 2 * r.massRow / (r.massRow + t)) := by
        gcongr
      have h0 := nashGap_belief_nonneg r t
      have := abs_le.1 h1
      rw [abs_le]
      constructor <;> linarith
    have hm : ∀ m : ℝ, 0 < m → Tendsto (fun t : ℕ => 2 * m / (m + t)) atTop (𝓝 0) := by
      intro m _
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ m tendsto_natCast_atTop_atTop)
    have hG : Tendsto (fun t : ℕ => nashGap u (belief r.priorCol r.massCol r.row t)
        (belief r.priorRow r.massRow r.col t) +
          3 * C * (2 * r.massCol / (r.massCol + t) + 2 * r.massRow / (r.massRow + t))) atTop
        (𝓝 0) := by
      simpa using (tendsto_nashGap_belief r).add (((hm _ r.massCol_pos).add
        (hm _ r.massRow_pos)).const_mul (3 * C))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hG.neg) hG
      (fun t => neg_le_of_abs_le (hbound t)) (fun t => (abs_le.1 (hbound t)).2)
  refine ⟨hlim, fun x y hxy => isBimatrixNash_of_nashGap_le u x y ?_⟩
  exact nashGap_le_of_clusterPt u (fun t i => by
    rw [abs_le]; constructor <;> linarith [frequency_mem_Icc r.row t i]) hlim x y hxy

end Run

/-! ### Two-player exact potential games -/

-- Payoffs with the same differences in the own action give the same differences of scores.
omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem score_sub_score_eq {A Φ : I → J → ℝ}
    (hA : ∀ i i' j, A i j - A i' j = Φ i j - Φ i' j) (p : StdSimplex ℝ J) (mass : ℝ)
    (obs : ℕ → J) (t : ℕ) (i i' : I) :
    score A p mass obs t i - score A p mass obs t i' =
      score Φ p mass obs t i - score Φ p mass obs t i' := by
  have e : ∀ C : I → J → ℝ, score C p mass obs t i - score C p mass obs t i' =
      mass * ∑ j, (C i j - C i' j) * p.weights j +
        ∑ s ∈ range t, (C i (obs s) - C i' (obs s)) := by
    intro C
    simp only [score, sub_mul, sum_sub_distrib]
    ring
  rw [e A, e Φ]
  simp only [hA]

-- A run of a two-player exact potential game is a run of the potential, with the same plays.
omit [DecidableEq I] [DecidableEq J] in
private theorem exists_run_potential {A B Φ : I → J → ℝ}
    (hA : ∀ i i' j, A i j - A i' j = Φ i j - Φ i' j)
    (hB : ∀ i j j', B i j - B i j' = Φ i j - Φ i j') (r : Run A B) :
    ∃ r' : Run Φ Φ, r'.row = r.row ∧ r'.col = r.col := by
  refine ⟨{ r with
    row_best := fun t i => ?_
    col_best := fun t j => ?_ }, rfl, rfl⟩
  · have h := r.row_best t i
    have e := score_sub_score_eq hA r.priorRow r.massRow r.col t i (r.row t)
    linarith
  · have h := r.col_best t j
    have e := score_sub_score_eq (A := Function.swap B) (Φ := Function.swap Φ)
      (fun j j' i => hB i j j') r.priorCol r.massCol r.row t j (r.col t)
    linarith

-- The Nash equilibria of a two-player exact potential game are those of the potential.
omit [DecidableEq I] [DecidableEq J] in
private theorem isBimatrixNash_of_potential {A B Φ : I → J → ℝ}
    (hA : ∀ i i' j, A i j - A i' j = Φ i j - Φ i' j)
    (hB : ∀ i j j', B i j - B i j' = Φ i j - Φ i j') {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (h : IsBimatrixNash Φ Φ x y) : IsBimatrixNash A B x y := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e : ∀ C : I → J → ℝ, bilinPayoff C (StdSimplex.single i) y - bilinPayoff C x y =
        ∑ k, x.weights k * ∑ j, (C i j - C k j) * y.weights j := by
      intro C
      have e1 : bilinPayoff C (StdSimplex.single i) y = ∑ j, C i j * y.weights j := by
        classical
        simp [bilinPayoff_eq_left, StdSimplex.weights_single, Finsupp.single_apply]
      rw [e1, bilinPayoff_eq_left]
      simp only [sub_mul, sum_sub_distrib, mul_sub, ← sum_mul, x.total_of_fintype, one_mul]
    have := h1 i
    have e1 := e A
    have e2 := e Φ
    simp only [hA] at e1
    linarith
  · have e : ∀ C : I → J → ℝ, bilinPayoff C x (StdSimplex.single j) - bilinPayoff C x y =
        ∑ l, y.weights l * ∑ i, x.weights i * (C i j - C i l) := by
      intro C
      rw [bilinPayoff_single_right, bilinPayoff_eq_right]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, y.total_of_fintype, one_mul]
    have := h2 j
    have e1 := e B
    have e2 := e Φ
    simp only [hB] at e1
    linarith

/-- **In fictitious play with positive prior counts in a finite two-player game with an exact
potential, every limit point of the pair of empirical frequencies is a Nash equilibrium.** Let
$A(i, j)$ and $B(i, j)$ be the payoffs of the row and column players in a finite game, and $\Phi$ a
real function with $A(i, j) - A(i', j) = \Phi(i, j) - \Phi(i', j)$ and
$B(i, j) - B(i, j') = \Phi(i, j) - \Phi(i, j')$ for all rows $i, i'$ and columns $j, j'$. Consider a
run of fictitious play: the row player starts with a prior distribution on the columns and a prior
count $m_r > 0$, the column player with a prior distribution on the rows and a prior count
$m_c > 0$, and in every round each player chooses an action with the largest payoff against the
weights given by the prior count times the prior distribution plus the counts of the opponent's
earlier actions, with ties broken arbitrarily, for the payoff $A$ of the row player and $B$ of the
column player. For $t \in \mathbb{N}$ let $x_t$ and $y_t$ be the empirical frequencies of the rows
and of the columns over the rounds $0, \dots, t - 1$ ($0$ for $t = 0$). Then:

1. $\max_i \sum_j \Phi(i, j) y_t(j) + \max_j \sum_i x_t(i) \Phi(i, j) - 2 \sum_i \sum_j x_t(i)
   \Phi(i, j) y_t(j) \to 0$ as $t \to \infty$;
2. every pair $(x, y)$ of mixed strategies such that, for every $\varepsilon > 0$ and every
   $N \in \mathbb{N}$, some $t \ge N$ has $|x_t(i) - x(i)| < \varepsilon$ for every row $i$ and
   $|y_t(j) - y(j)| < \varepsilon$ for every column $j$ is a Nash equilibrium of the game
   $(A, B)$.

Source: in substance, D. Monderer and L. S. Shapley, *Fictitious Play Property for Games with
Identical Interests*, Journal of Economic Theory 68 (1996); the exact potential is that of
D. Monderer and L. S. Shapley, *Potential Games*, Games and Economic Behavior 14 (1996). Derived
here: this form, with prior counts and arbitrary ties, with its proof. -/
theorem tendsto_nashGap_frequency_of_potential [Nonempty I] [Nonempty J] {A B Φ : I → J → ℝ}
    (hA : ∀ i i' j, A i j - A i' j = Φ i j - Φ i' j)
    (hB : ∀ i j j', B i j - B i j' = Φ i j - Φ i j') (r : Run A B) :
    Tendsto (fun t => nashGap Φ (frequency r.row t) (frequency r.col t)) atTop (𝓝 0) ∧
    ∀ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J),
      (∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, (∀ i, |frequency r.row t i - x.weights i| < ε) ∧
        ∀ j, |frequency r.col t j - y.weights j| < ε) →
      IsBimatrixNash A B x y := by
  obtain ⟨r', hrow, hcol⟩ := exists_run_potential hA hB r
  have h := tendsto_nashGap_frequency r'
  rw [hrow, hcol] at h
  exact ⟨h.1, fun x y hxy => isBimatrixNash_of_potential hA hB (h.2 x y hxy)⟩

/-! ### Two players who never coordinate -/

-- The weights of the uniform law on two actions.
private theorem barycenter_two_weights (i : Fin 2) :
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)).weights i = 1 / 2 := by
  rw [StdSimplex.weights_barycenter_apply]
  norm_num

/-- **Alternating actions.** For actions $a, b \in \{0, 1\}$, the sequence that plays $a$ in the
even rounds and $b$ in the odd rounds.

Source: introduced here as notation. -/
def evenOdd (a b : Fin 2) (t : ℕ) : Fin 2 := if t % 2 = 0 then a else b

private theorem card_even (t : ℕ) : #{s ∈ range t | s % 2 = 0} = (t + 1) / 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

private theorem card_odd (t : ℕ) : #{s ∈ range t | ¬ s % 2 = 0} = t / 2 := by
  have h := card_filter_add_card_filter_not (s := range t) (fun s => s % 2 = 0)
  rw [card_range, card_even] at h
  omega

-- The counts of the alternating plays.
private theorem card_evenOdd (t : ℕ) (i : Fin 2) :
    #{s ∈ range t | evenOdd 0 1 s = i} = if i = 0 then (t + 1) / 2 else t / 2 := by
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [← card_even t]
    congr 1
    ext s
    by_cases h : s % 2 = 0 <;> simp [h, evenOdd]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [← card_odd t]
    congr 1
    ext s
    by_cases h : s % 2 = 0 <;> simp [h, evenOdd]

private theorem card_evenOdd' (t : ℕ) (j : Fin 2) :
    #{s ∈ range t | evenOdd 1 0 s = j} = if j = 1 then (t + 1) / 2 else t / 2 := by
  fin_cases j
  · simp only [Fin.zero_eta, zero_ne_one, ↓reduceIte]
    rw [← card_odd t]
    congr 1
    ext s
    by_cases h : s % 2 = 0 <;> simp [h, evenOdd]
  · simp only [Fin.mk_one, ↓reduceIte]
    rw [← card_even t]
    congr 1
    ext s
    by_cases h : s % 2 = 0 <;> simp [h, evenOdd]

-- The score of an action in the coordination game.
private theorem score_coordination (obs : ℕ → Fin 2) (t : ℕ) (i : Fin 2) :
    score IdentityCoordination.payoff StdSimplex.barycenter 1 obs t i =
      1 / 2 + #{s ∈ range t | obs s = i} := by
  have h1 : ∑ j, IdentityCoordination.payoff i j *
      (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)).weights j = 1 / 2 := by
    simp only [barycenter_two_weights, IdentityCoordination.payoff, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte]
  have h2 : ∑ s ∈ range t, IdentityCoordination.payoff i (obs s) = #{s ∈ range t | obs s = i} := by
    rw [sum_range_comp obs (IdentityCoordination.payoff i)]
    simp only [IdentityCoordination.payoff, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ↓reduceIte]
  rw [score, h1, h2, one_mul]

/-- **A run of fictitious play that never coordinates.** In the coordination game on two actions,
both players start from the uniform prior with prior count $1$; the row player plays $0$ in the
even rounds and $1$ in the odd rounds, and the column player plays $1$ in the even rounds and $0$
in the odd rounds. Every choice is a best reply to the belief: in the even rounds both players
are indifferent, and in the odd rounds each player chooses the action that the opponent has
played once more often than the other one.

Source: introduced here, as notation. -/
noncomputable def alternatingRun :
    Run (IdentityCoordination.payoff (A := Fin 2)) IdentityCoordination.payoff where
  row := evenOdd 0 1
  col := evenOdd 1 0
  priorRow := StdSimplex.barycenter
  priorCol := StdSimplex.barycenter
  massRow := 1
  massCol := 1
  massRow_pos := one_pos
  massCol_pos := one_pos
  row_best t i := by
    rw [score_coordination, score_coordination, card_evenOdd', card_evenOdd',
      add_le_add_iff_left, Nat.cast_le]
    simp only [evenOdd]
    split_ifs <;> simp_all <;> omega
  col_best t j := by
    have e : Function.swap (IdentityCoordination.payoff (A := Fin 2)) =
        IdentityCoordination.payoff := by
      funext a b
      simp only [Function.swap, IdentityCoordination.payoff, eq_comm]
    rw [e, score_coordination, score_coordination, card_evenOdd, card_evenOdd,
      add_le_add_iff_left, Nat.cast_le]
    simp only [evenOdd]
    split_ifs <;> simp_all <;> omega

-- A count of about half of the rounds, divided by the number of rounds, tends to `1 / 2`.
private theorem tendsto_half_count {c : ℕ → ℕ} (hc : ∀ t, t ≤ 2 * c t + 1 ∧ 2 * c t ≤ t + 1) :
    Tendsto (fun t : ℕ => (c t : ℝ) / t) atTop (𝓝 (1 / 2)) := by
  have hb : ∀ t : ℕ, 1 ≤ t → |(c t : ℝ) / t - 1 / 2| ≤ 1 / t := by
    intro t ht
    have htr : (0 : ℝ) < t := by exact_mod_cast ht
    have h1 : (t : ℝ) ≤ 2 * c t + 1 := by exact_mod_cast (hc t).1
    have h2 : 2 * (c t : ℝ) ≤ t + 1 := by exact_mod_cast (hc t).2
    have e : (c t : ℝ) / t - 1 / 2 = (2 * c t - t) / (2 * t) := by field_simp
    have h3 : |2 * (c t : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t), div_le_div_iff₀ (by positivity)
      htr]
    nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_of_max_le_right ht
  have htN : (N : ℝ) ≤ t := by exact_mod_cast le_of_max_le_left ht
  rw [Real.dist_eq]
  calc |(c t : ℝ) / t - 1 / 2| ≤ 1 / t := hb t ht1
    _ < ε := by
        rw [div_lt_iff₀ (by exact_mod_cast ht1)]
        rw [div_lt_iff₀ hε] at hN
        nlinarith

/-- **In the coordination game on two actions, fictitious play can miscoordinate in every
round, while the empirical frequencies tend to the mixed equilibrium, which has payoff $1/2$.**
For the run of fictitious play that starts from uniform priors with prior counts $1$ and in which
the row player plays $0, 1, 0, 1, \dots$ and the column player plays $1, 0, 1, 0, \dots$:

1. in every round the two players choose different actions, so that both receive $0$;
2. the frequency of each row and of each column over the first $t$ rounds tends to $1/2$;
3. the pair of uniform laws is a Nash equilibrium of the coordination game;
4. its expected payoff is $1/2$.

Source: in substance, a run of fictitious play in this game in which the players choose different
actions in every round while the frequencies tend to $1/2$ (items 1 and 2) is an example of D.
Fudenberg and D. K. Levine, *The Theory of Learning in Games*, MIT Press (1998); item 3 also follows
from the theorem of D. Monderer and L. S. Shapley, *Fictitious Play Property for Games with
Identical Interests*, Journal of Economic Theory 68 (1996). Derived here: this run, with uniform
priors, prior counts $1$ and the ties broken in the even rounds, and item 4, with their proofs. -/
theorem alternatingRun_never_coordinates :
    (∀ t, IdentityCoordination.payoff (alternatingRun.row t) (alternatingRun.col t) = 0) ∧
      (∀ i, Tendsto (fun t => frequency alternatingRun.row t i) atTop (𝓝 (1 / 2))) ∧
      (∀ j, Tendsto (fun t => frequency alternatingRun.col t j) atTop (𝓝 (1 / 2))) ∧
      IsBimatrixNash (IdentityCoordination.payoff (A := Fin 2)) IdentityCoordination.payoff
        StdSimplex.barycenter StdSimplex.barycenter ∧
      bilinPayoff (IdentityCoordination.payoff (A := Fin 2)) StdSimplex.barycenter
        StdSimplex.barycenter = 1 / 2 := by
  have hrow : ∀ i, Tendsto (fun t => frequency alternatingRun.row t i) atTop (𝓝 (1 / 2)) := by
    intro i
    simp only [frequency]
    apply tendsto_half_count
    intro t
    change t ≤ 2 * #{s ∈ range t | evenOdd 0 1 s = i} + 1 ∧
      2 * #{s ∈ range t | evenOdd 0 1 s = i} ≤ t + 1
    rw [card_evenOdd]
    split_ifs <;> omega
  have hcol : ∀ j, Tendsto (fun t => frequency alternatingRun.col t j) atTop (𝓝 (1 / 2)) := by
    intro j
    simp only [frequency]
    apply tendsto_half_count
    intro t
    change t ≤ 2 * #{s ∈ range t | evenOdd 1 0 s = j} + 1 ∧
      2 * #{s ∈ range t | evenOdd 1 0 s = j} ≤ t + 1
    rw [card_evenOdd']
    split_ifs <;> omega
  refine ⟨fun t => ?_, hrow, hcol, ?_, ?_⟩
  · change IdentityCoordination.payoff (evenOdd 0 1 t) (evenOdd 1 0 t) = 0
    simp only [evenOdd, IdentityCoordination.payoff]
    split_ifs <;> simp_all
  · refine (tendsto_nashGap_frequency alternatingRun).2 StdSimplex.barycenter
      StdSimplex.barycenter fun ε hε N => ?_
    have hr := fun i => Metric.tendsto_atTop.1 (hrow i) ε hε
    have hc := fun j => Metric.tendsto_atTop.1 (hcol j) ε hε
    choose Nr hNr using hr
    choose Nc hNc using hc
    set n := max N (max (max (Nr 0) (Nr 1)) (max (Nc 0) (Nc 1))) with hn
    refine ⟨n, le_max_left _ _, fun i => ?_, fun j => ?_⟩
    · rw [barycenter_two_weights]
      have hi : Nr i ≤ n := by fin_cases i <;> simp [hn]
      have := hNr i n hi
      rwa [Real.dist_eq] at this
    · rw [barycenter_two_weights]
      have hj : Nc j ≤ n := by fin_cases j <;> simp [hn]
      have := hNc j n hj
      rwa [Real.dist_eq] at this
  · rw [bilinPayoff]
    simp only [barycenter_two_weights, IdentityCoordination.payoff, Fin.sum_univ_two]
    norm_num

end MathlibExt.GameTheory.FictitiousPlay
