/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distances in an abstraction as heuristics

A pattern database replaces a search problem by a smaller, abstract one and uses the distance in the
abstract problem as a heuristic. Is this heuristic admissible and consistent, and when may two such
heuristics be added? It is admissible and consistent when goals are sent to goals and every step is
matched by an abstract plan costing at most the step, and two of them may be added when the abstract
costs charged to every step add up to at most its cost. On the grid with king moves the two
coordinate distances are each admissible, but their plain sum is twice the true distance at
$(3, 3)$.

**Setting.** Let $P$ and $P'$ be deterministic search problems with nonnegative step costs. An
abstraction of $P$ into $P'$ is a map $\alpha$ of the states of $P$ to those of $P'$ that sends
goals to goals, with a charge $\kappa(s, a) \ge 0$ for every step such that $P'$ has a plan from
$\alpha(s)$ to the image of the state that the step reaches, of cost at most $\kappa(s, a)$. The
heuristic $h_\alpha(s)$ is the infimum in $[0, \infty]$ of the costs of plans from $\alpha(s)$ to a
goal in $P'$. The empty infimum is $\infty$.

* `IsAbstraction`: abstractions with charges.
* `abstraction_admissible_consistent`: for an abstraction whose charges are at most the step costs,
  $h_\alpha$ is $0$ at goals, consistent, $h_\alpha(s) \le c(s, a) + h_\alpha(s')$ for every step
  from $s$ to $s'$ of cost $c(s, a)$, and admissible, at most the infimum of solution costs from
  $s$.
* `add_abstraction_admissible_consistent`: for two abstractions whose charges add up to at most
  the step costs, $h_{\alpha_1} + h_{\alpha_2}$ is consistent and admissible.
* `aStarTree_abstraction_optimal`: for decidable equality of concrete states, finitely many listed
  actions at every concrete state, concrete step costs at least some $\varepsilon > 0$, a solution
  from the start and an abstraction whose charges are at most the step costs, A\* tree search with
  $h_\alpha$ as heuristic, $\infty$ read as $0$, returns a solution of least cost after enough
  removals from its frontier.
* `lineProblem`, `gridProblem`, `rookMoves`, `kingMoves`: the line of the integers with steps
  $\pm 1$ of cost $w$ and goal $0$; the grid $\mathbb Z^2$ with a set of moves of cost $1$ and goal
  the origin; the moves of a rook and of a king by one square.
* `grid_rook_and_king`: the distance from $x$ to $0$ on the line with steps of cost $w$ is $w |x|$.
  With rook moves the two coordinates are abstractions charged by the coordinate that each move
  changes, and $|x| + |y|$ is the distance from $(x, y)$. With king moves each coordinate is an
  abstraction with charge $1$, the distance from $(3, 3)$ is $3$, and the plain sum of the
  coordinate distances is $6$. With king moves and the line of steps of cost $1/2$, each coordinate
  is an abstraction with charge $1/2$; their sum at $(3, 1)$ is $2$, below the maximum $3$ of the
  unit-cost coordinate distances, which is the distance from $(3, 1)$.

**Reading.** On the grid with rook moves every move changes one coordinate and is charged to it, so
the two coordinate distances may be added, and their sum $|x| + |y|$ is the exact distance. With
king moves a diagonal move changes both coordinates and is charged in full to each of them by the
plain sum: at $(3, 3)$ the plain sum is $6$ while the distance is $3$, so the plain sum is not
admissible. Charging half of every move to each coordinate gives the admissible sum $(|x| + |y|)/2$,
which at $(3, 1)$ is $2$, below the maximum of the two unit-cost coordinate distances, $3$, the
exact distance there.

## References

* R. C. Holte, M. B. Perez, R. M. Zimmer and A. J. MacDonald, *Hierarchical A\*: searching
  abstraction hierarchies efficiently*, Proceedings of the Thirteenth National Conference on
  Artificial Intelligence (AAAI), 1996.
* J. C. Culberson and J. Schaeffer, *Pattern databases*, Computational Intelligence 14 (1998).
* R. E. Korf and A. Felner, *Disjoint pattern database heuristics*, Artificial Intelligence 134
  (2002).
* F. Yang, J. Culberson, R. Holte, U. Zahavi and A. Felner, *A general theory of additive state
  space abstractions*, Journal of Artificial Intelligence Research 32 (2008).
* P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics 4 (1968).
* M. Katz and C. Domshlak, *Optimal additive composition of abstraction-based admissible
  heuristics*, Proceedings of the Eighteenth International Conference on Automated Planning and
  Scheduling (ICAPS), 2008.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Cslib.Planning.AbstractionHeuristics

open Cslib.Planning.DeterministicSearch

variable {S S' : Type*}

/-- **Abstractions with charges.** For deterministic search problems $P$ and $P'$, a map $\alpha$
of the states of $P$ to those of $P'$ and a charge $\kappa(s, a) \ge 0$ for every state $s$ and
action $a$ at $s$: $\alpha$ sends every goal of $P$ to a goal of $P'$, and for every step of $P$
from $s$ by $a$ to $s'$, the problem $P'$ has a plan from $\alpha(s)$ that ends at $\alpha(s')$
and costs at most $\kappa(s, a)$.

Source: in substance, the additive abstractions of F. Yang, J. Culberson, R. Holte, U. Zahavi and
A. Felner, *A general theory of additive state space abstractions*, Journal of Artificial
Intelligence Research 32 (2008), in which every step is charged part of its cost; written here with
charges and abstract plans. -/
structure IsAbstraction (P : Problem S) (P' : Problem S') (α : S → S')
    (κ : ∀ s, P.Action s → ℝ≥0) : Prop where
  /-- Goals are sent to goals. -/
  goal : ∀ s, P.goal s → P'.goal (α s)
  /-- Every step is matched by an abstract plan of cost at most its charge. -/
  step : ∀ s (a : P.Action s), ∃ q : P'.Plan (α s), q.endState = α (P.step s a) ∧ q.cost ≤ κ s a

-- Concatenation of plans.
private def append {Q : Problem S'} : {x : S'} → (q : Q.Plan x) → Q.Plan q.endState → Q.Plan x
  | _, .nil _, r => r
  | _, .cons a tail, r => .cons a (append tail r)

private theorem append_endState {Q : Problem S'} {x : S'} (q : Q.Plan x) (r : Q.Plan q.endState) :
    (append q r).endState = r.endState := by
  induction q with
  | nil => rfl
  | cons a tail ih => exact ih r

private theorem append_cost {Q : Problem S'} {x : S'} (q : Q.Plan x) (r : Q.Plan q.endState) :
    (append q r).cost = q.cost + r.cost := by
  induction q with
  | nil => exact (zero_add _).symm
  | cons a tail ih =>
    change _ + (append tail r).cost = _ + tail.cost + r.cost
    rw [ih r, add_assoc]
    rfl

-- The optimal cost is at most the cost of a plan plus the optimal cost from its end.
private theorem optimalCost_le_cost_add {Q : Problem S'} {x : S'} (q : Q.Plan x) :
    Q.optimalCost x ≤ q.cost + Q.optimalCost q.endState := by
  unfold Problem.optimalCost
  rw [ENNReal.add_iInf]
  refine le_iInf fun r => ?_
  have hr : Q.goal (append q r.1).endState := by rw [append_endState]; exact r.2
  calc (⨅ p : Q.Solution x, (p.1.cost : ℝ≥0∞)) ≤ ((append q r.1).cost : ℝ≥0∞) :=
        iInf_le (fun p : Q.Solution x => (p.1.cost : ℝ≥0∞)) ⟨append q r.1, hr⟩
    _ = q.cost + r.1.cost := by rw [append_cost]; push_cast; rfl

-- A function that vanishes at goals and is consistent is at most the optimal cost.
private theorem le_optimalCost_of_consistent {P : Problem S} (H : S → ℝ≥0∞)
    (hgoal : ∀ s, P.goal s → H s = 0)
    (hcons : ∀ s (a : P.Action s), H s ≤ P.stepCost s a + H (P.step s a)) (s : S) :
    H s ≤ P.optimalCost s := by
  have hplan : ∀ (p : P.Plan s), P.goal p.endState → H s ≤ p.cost := by
    intro p
    induction p with
    | nil s => intro hg; simp [hgoal s hg]
    | cons a tail ih =>
      intro hg
      calc _ ≤ P.stepCost _ a + H (P.step _ a) := hcons _ a
        _ ≤ P.stepCost _ a + tail.cost := add_le_add le_rfl (ih hg)
        _ = _ := by simp [Problem.Plan.cost]
  exact le_iInf fun p => hplan p.1 p.2

-- The distance in an abstraction decreases by at most the charge along a step.
private theorem abstract_le_charge_add {P : Problem S} {P' : Problem S'} {α : S → S'}
    {κ : ∀ s, P.Action s → ℝ≥0} (hα : IsAbstraction P P' α κ) (s : S) (a : P.Action s) :
    P'.optimalCost (α s) ≤ κ s a + P'.optimalCost (α (P.step s a)) := by
  obtain ⟨q, hq, hc⟩ := hα.step s a
  calc _ ≤ q.cost + P'.optimalCost q.endState := optimalCost_le_cost_add q
    _ ≤ κ s a + P'.optimalCost (α (P.step s a)) := by
        rw [hq]
        exact add_le_add (ENNReal.coe_le_coe.2 hc) le_rfl

/-- **In deterministic search with nonnegative costs, a goal-preserving state map gives an
admissible and consistent abstract goal distance if each step is matched between its images by a
plan costing at most its charge and the charge is at most the step cost.** Let $P,P'$ be
deterministic search problems with nonnegative costs. Let $\alpha$ send goals to goals and match
each step from $s$ by $a$ to $s'$ by a plan from $\alpha(s)$ to $\alpha(s')$ costing at most
$\kappa(s,a)$, with $0 \le \kappa(s,a) \le c(s,a)$, where $c$ is the concrete step cost. Let $h(s)$
be the infimum of solution costs from $\alpha(s)$ in $P'$, with empty infimum $\infty$. Then:

1. $h(s) = 0$ at every goal $s$ of $P$;
2. $h(s) \le c(s, a) + h(s')$ for every step of $P$ from $s$ by $a$ to $s'$;
3. $h(s)$ is at most the infimum of solution costs from $s$ in $P$, with empty infimum $\infty$.

Source: in substance, distances in an abstraction as heuristics are in R. C. Holte, M. B. Perez, R.
M. Zimmer and A. J. MacDonald, *Hierarchical A\*: searching abstraction hierarchies efficiently*,
Proceedings of the Thirteenth National Conference on Artificial Intelligence (AAAI), 1996, and, for
pattern databases, in J. C. Culberson and J. Schaeffer, *Pattern databases*, Computational
Intelligence 14 (1998); their admissibility and consistency when the costs are shared are in F.
Yang, J. Culberson, R. Holte, U. Zahavi and A. Felner, *A general theory of additive state space
abstractions*, Journal of Artificial Intelligence Research 32 (2008). Written here with charges and
abstract plans, and the proofs are derived here. -/
theorem abstraction_admissible_consistent {P : Problem S} {P' : Problem S'} {α : S → S'}
    {κ : ∀ s, P.Action s → ℝ≥0} (hα : IsAbstraction P P' α κ)
    (hκ : ∀ s a, κ s a ≤ P.stepCost s a) :
    (∀ s, P.goal s → P'.optimalCost (α s) = 0) ∧
      (∀ s (a : P.Action s), P'.optimalCost (α s) ≤
        P.stepCost s a + P'.optimalCost (α (P.step s a))) ∧
      ∀ s, P'.optimalCost (α s) ≤ P.optimalCost s := by
  have hgoal : ∀ s, P.goal s → P'.optimalCost (α s) = 0 :=
    fun s hs => Problem.optimalCost_eq_zero_of_goal (hα.goal s hs)
  have hcons : ∀ s (a : P.Action s), P'.optimalCost (α s) ≤
      P.stepCost s a + P'.optimalCost (α (P.step s a)) := fun s a =>
    (abstract_le_charge_add hα s a).trans (add_le_add (ENNReal.coe_le_coe.2 (hκ s a)) le_rfl)
  exact ⟨hgoal, hcons, le_optimalCost_of_consistent _ hgoal hcons⟩

/-- **In deterministic search with nonnegative costs, the sum of two abstract goal distances is
admissible and consistent if both state maps preserve goals and each step has matching abstract
plans whose charges cover their costs and together do not exceed the step cost.** Let $P,P_1,P_2$ be
deterministic search problems with nonnegative costs. For $i=1,2$, let $\alpha_i$ send goals to
goals and match each step from $s$ by $a$ to $s'$ by a plan from $\alpha_i(s)$ to $\alpha_i(s')$
costing at most $\kappa_i(s,a) \ge 0$. Suppose $\kappa_1(s,a)+\kappa_2(s,a) \le c(s,a)$ for every
step of concrete cost $c(s,a)$. Let $h_i(s)$ be the infimum of solution costs from $\alpha_i(s)$ in
$P_i$, with empty infimum $\infty$. Then:

1. $h_1(s) + h_2(s) \le c(s, a) + h_1(s') + h_2(s')$ for every step of $P$ from $s$ by $a$ to $s'$;
2. $h_1(s) + h_2(s)$ is at most the infimum of solution costs from $s$ in $P$, with empty infimum
   $\infty$.

Source: in substance, the admissibility and consistency of additive abstraction heuristics are in F.
Yang, J. Culberson, R. Holte, U. Zahavi and A. Felner, *A general theory of additive state space
abstractions*, Journal of Artificial Intelligence Research 32 (2008), and the admissibility for
disjoint pattern databases is in R. E. Korf and A. Felner, *Disjoint pattern database heuristics*,
Artificial Intelligence 134 (2002). Written here for two maps with charges and abstract plans, and
the proofs are derived here. -/
theorem add_abstraction_admissible_consistent {S₁ S₂ : Type*} {P : Problem S}
    {P₁ : Problem S₁} {P₂ : Problem S₂} {α₁ : S → S₁} {α₂ : S → S₂}
    {κ₁ κ₂ : ∀ s, P.Action s → ℝ≥0} (h₁ : IsAbstraction P P₁ α₁ κ₁)
    (h₂ : IsAbstraction P P₂ α₂ κ₂) (hκ : ∀ s a, κ₁ s a + κ₂ s a ≤ P.stepCost s a) :
    (∀ s (a : P.Action s), P₁.optimalCost (α₁ s) + P₂.optimalCost (α₂ s) ≤
        P.stepCost s a + (P₁.optimalCost (α₁ (P.step s a)) + P₂.optimalCost (α₂ (P.step s a)))) ∧
      ∀ s, P₁.optimalCost (α₁ s) + P₂.optimalCost (α₂ s) ≤ P.optimalCost s := by
  have hgoal : ∀ s, P.goal s → P₁.optimalCost (α₁ s) + P₂.optimalCost (α₂ s) = 0 := fun s hs => by
    rw [Problem.optimalCost_eq_zero_of_goal (h₁.goal s hs),
      Problem.optimalCost_eq_zero_of_goal (h₂.goal s hs), add_zero]
  have hcons : ∀ s (a : P.Action s), P₁.optimalCost (α₁ s) + P₂.optimalCost (α₂ s) ≤
      P.stepCost s a + (P₁.optimalCost (α₁ (P.step s a)) + P₂.optimalCost (α₂ (P.step s a))) := by
    intro s a
    calc _ ≤ (κ₁ s a + P₁.optimalCost (α₁ (P.step s a))) +
          (κ₂ s a + P₂.optimalCost (α₂ (P.step s a))) :=
          add_le_add (abstract_le_charge_add h₁ s a) (abstract_le_charge_add h₂ s a)
      _ = ((κ₁ s a + κ₂ s a : ℝ≥0) : ℝ≥0∞) +
          (P₁.optimalCost (α₁ (P.step s a)) + P₂.optimalCost (α₂ (P.step s a))) := by
          push_cast
          ring
      _ ≤ _ := add_le_add (ENNReal.coe_le_coe.2 (hκ s a)) le_rfl
  exact ⟨hcons, le_optimalCost_of_consistent _ hgoal hcons⟩

/-- **For decidable equality of concrete states, finitely many listed actions per state, step costs
bounded below by some $\varepsilon > 0$, a solution from the start and an abstraction whose charges
are at most the step costs, A\* tree search with the abstract distance, $\infty$ read as $0$,
returns a least-cost solution given enough fuel.** Let $P$ have finitely many listed actions at
every state, decidable equality of states, step costs at least some $\varepsilon > 0$ and a solution
from its start, and let $\alpha$ be an abstraction of $P$ into $P'$ whose charges are at most the
step costs. Let $h(s)$ be the infimum of solution costs from $\alpha(s)$ in $P'$, with the empty
infimum $\infty$ read as $0$. Then there are a solution from the start of least cost and a natural
number $N$ such that A\* tree search with heuristic $h$ returns that solution with its cost whenever
it may perform at least $N$ removals.

Source: an application of the optimality of A\* under a heuristic that never exceeds the least cost
from a state to a goal, of P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the
heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics
4 (1968); written here for the distances in an abstraction, with $\infty$ read as $0$. -/
theorem aStarTree_abstraction_optimal [DecidableEq S] {P : Problem S} [∀ s, FinEnum (P.Action s)]
    {P' : Problem S'} {α : S → S'} {κ : ∀ s, P.Action s → ℝ≥0} (hα : IsAbstraction P P' α κ)
    (hκ : ∀ s a, κ s a ≤ P.stepCost s a) {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) (hsol : Nonempty (P.Solution P.initial)) :
    ∃ sol : P.Solution P.initial, (sol.1.cost : ℝ≥0∞) = P.optimalCost P.initial ∧
      ∃ N : ℕ, ∀ fuel ≥ N, aStarTree P (fun s => (P'.optimalCost (α s)).toNNReal) fuel =
        .success sol.1 sol.1.cost := by
  have hadm : ∀ s, (((P'.optimalCost (α s)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ P.optimalCost s := by
    intro s
    by_cases htop : P'.optimalCost (α s) = ⊤
    · rw [htop, ENNReal.toNNReal_top, ENNReal.coe_zero]
      exact bot_le
    · rw [ENNReal.coe_toNNReal htop]
      exact (abstraction_admissible_consistent hα hκ).2.2 s
  exact (aStarTree_optimal P hε hcost hsol _ hadm).1

/-- **The line with steps of cost $w$.** For $w \ge 0$, the deterministic search problem whose
states are the integers, whose actions at every state are the two steps $+1$ and $-1$, each of
cost $w$, whose goal is $0$ and whose start is $0$.

Source: introduced here as notation. -/
abbrev lineProblem (w : ℝ≥0) : Problem ℤ where
  initial := 0
  Action _ := Bool
  step x b := if b then x + 1 else x - 1
  goal x := x = 0
  goalDecidable := inferInstance
  stepCost _ _ := w

/-- **The grid with a set of moves.** For a set $M$ of vectors of $\mathbb Z^2$, the
deterministic search problem whose states are the points of $\mathbb Z^2$, whose actions at every
point are the moves $d \in M$, leading from $s$ to $s + d$ at cost $1$, whose goal is the origin
and whose start is the origin.

Source: introduced here as notation. -/
abbrev gridProblem (M : Set (ℤ × ℤ)) : Problem (ℤ × ℤ) where
  initial := (0, 0)
  Action _ := M
  step s d := s + d.1
  goal s := s = (0, 0)
  goalDecidable := inferInstance
  stepCost _ _ := 1

/-- **Rook moves by one square.** The vectors $d$ of $\mathbb Z^2$ with $|d_1| + |d_2| = 1$: a step
of $\pm 1$ in one coordinate.

Source: introduced here as notation. -/
def rookMoves : Set (ℤ × ℤ) := {d | |d.1| + |d.2| = 1}

/-- **King moves.** The eight nonzero vectors of $\mathbb Z^2$ whose coordinates lie in
$\{-1, 0, 1\}$.

Source: introduced here as notation. -/
def kingMoves : Set (ℤ × ℤ) := {d | d ≠ (0, 0) ∧ |d.1| ≤ 1 ∧ |d.2| ≤ 1}

-- The four rook moves.
private theorem mem_rookMoves (d : ℤ × ℤ) :
    d ∈ rookMoves ↔ d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
  obtain ⟨a, b⟩ := d
  simp only [rookMoves, Set.mem_ofPred_eq, Prod.mk.injEq]
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] <;> omega

-- A plan on the line to `0` costs at least `w` times the distance.
private theorem lineProblem_cost_ge (w : ℝ≥0) {x : ℤ} (p : (lineProblem w).Plan x)
    (hp : p.endState = 0) : w * x.natAbs ≤ p.cost := by
  induction p with
  | nil x =>
    change x = 0 at hp
    simp [hp]
  | cons b tail ih =>
    rename_i x
    have h := ih hp
    have hstep : x.natAbs ≤ ((lineProblem w).step x b).natAbs + 1 := by
      change x.natAbs ≤ (if b then x + 1 else x - 1).natAbs + 1
      split_ifs <;> omega
    change w * x.natAbs ≤ w + tail.cost
    calc w * (x.natAbs : ℝ≥0) ≤ w * (((lineProblem w).step x b).natAbs + 1 : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) bot_le
      _ = w + w * ((lineProblem w).step x b).natAbs := by push_cast; ring
      _ ≤ w + tail.cost := add_le_add le_rfl h

-- A plan on the line to `0` of cost `w` times the distance.
private theorem exists_line_plan (w : ℝ≥0) (n : ℕ) :
    ∀ x : ℤ, x.natAbs = n → ∃ p : (lineProblem w).Plan x, p.endState = 0 ∧ p.cost = w * n := by
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    exact ⟨.nil 0, rfl, by simp [Problem.Plan.cost]⟩
  | succ n ih =>
    intro x hx
    obtain ⟨q, hq, hc⟩ := ih ((lineProblem w).step x (decide (x < 0))) (by
      change (if decide (x < 0) then x + 1 else x - 1).natAbs = n
      by_cases h : x < 0 <;> simp [h] <;> omega)
    refine ⟨.cons (decide (x < 0)) q, hq, ?_⟩
    change w + q.cost = _
    rw [hc]
    push_cast
    ring

-- The distance on the line.
private theorem lineProblem_optimalCost (w : ℝ≥0) (x : ℤ) :
    (lineProblem w).optimalCost x = ((w * x.natAbs : ℝ≥0) : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf fun p => ENNReal.coe_le_coe.2 (lineProblem_cost_ge w p.1 p.2))
  obtain ⟨p, hp, hc⟩ := exists_line_plan w x.natAbs x rfl
  calc _ ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hp⟩
    _ = _ := by rw [hc]

-- Projecting the grid on its first coordinate is an abstraction into the line.
private theorem isAbstraction_fst {M : Set (ℤ × ℤ)} (hM : ∀ d ∈ M, |d.1| ≤ 1) {w : ℝ≥0}
    {κ : ∀ s, (gridProblem M).Action s → ℝ≥0}
    (hκ : ∀ s (d : (gridProblem M).Action s), (d : ℤ × ℤ).1 ≠ 0 → w ≤ κ s d) :
    IsAbstraction (gridProblem M) (lineProblem w) Prod.fst κ := by
  refine ⟨fun s hs => by change s = (0, 0) at hs; subst hs; rfl, fun s d => ?_⟩
  have hd := hM d.1 d.2
  rcases (abs_le.1 hd) with ⟨h1, h2⟩
  by_cases h0 : (d : ℤ × ℤ).1 = 0
  · refine ⟨.nil s.1, ?_, by simp [Problem.Plan.cost]⟩
    change s.1 = (s + d.1).1
    simp [h0]
  · refine ⟨.cons (decide (0 < (d : ℤ × ℤ).1)) (.nil _), ?_, ?_⟩
    · change (if decide (0 < (d : ℤ × ℤ).1) then s.1 + 1 else s.1 - 1) = (s + d.1).1
      simp only [Prod.fst_add]
      by_cases hpos : 0 < (d : ℤ × ℤ).1
      · simp only [hpos, decide_true, ↓reduceIte]
        omega
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    · change w + 0 ≤ κ s d
      rw [add_zero]
      exact hκ s d h0

-- Projecting the grid on its second coordinate is an abstraction into the line.
private theorem isAbstraction_snd {M : Set (ℤ × ℤ)} (hM : ∀ d ∈ M, |d.2| ≤ 1) {w : ℝ≥0}
    {κ : ∀ s, (gridProblem M).Action s → ℝ≥0}
    (hκ : ∀ s (d : (gridProblem M).Action s), (d : ℤ × ℤ).2 ≠ 0 → w ≤ κ s d) :
    IsAbstraction (gridProblem M) (lineProblem w) Prod.snd κ := by
  refine ⟨fun s hs => by change s = (0, 0) at hs; subst hs; rfl, fun s d => ?_⟩
  have hd := hM d.1 d.2
  rcases (abs_le.1 hd) with ⟨h1, h2⟩
  by_cases h0 : (d : ℤ × ℤ).2 = 0
  · refine ⟨.nil s.2, ?_, by simp [Problem.Plan.cost]⟩
    change s.2 = (s + d.1).2
    simp [h0]
  · refine ⟨.cons (decide (0 < (d : ℤ × ℤ).2)) (.nil _), ?_, ?_⟩
    · change (if decide (0 < (d : ℤ × ℤ).2) then s.2 + 1 else s.2 - 1) = (s + d.1).2
      simp only [Prod.snd_add]
      by_cases hpos : 0 < (d : ℤ × ℤ).2
      · simp only [hpos, decide_true, ↓reduceIte]
        omega
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    · change w + 0 ≤ κ s d
      rw [add_zero]
      exact hκ s d h0

-- A plan of rook moves to the origin of cost the sum of the distances.
private theorem exists_rook_plan (n : ℕ) :
    ∀ s : ℤ × ℤ, s.1.natAbs + s.2.natAbs = n →
      ∃ p : (gridProblem rookMoves).Plan s, p.endState = (0, 0) ∧ p.cost = n := by
  induction n with
  | zero =>
    intro s h
    have hs : s = (0, 0) := Prod.ext (by simp; omega) (by simp; omega)
    subst hs
    exact ⟨.nil _, rfl, by simp [Problem.Plan.cost]⟩
  | succ n ih =>
    intro s h
    obtain ⟨d, hd, hnorm⟩ : ∃ d ∈ rookMoves, (s + d).1.natAbs + (s + d).2.natAbs = n := by
      by_cases hx : s.1 = 0
      · by_cases hy : s.2 < 0
        · exact ⟨(0, 1), by simp [rookMoves], by simp; omega⟩
        · exact ⟨(0, -1), by simp [rookMoves], by simp; omega⟩
      · by_cases hx' : s.1 < 0
        · exact ⟨(1, 0), by simp [rookMoves], by simp; omega⟩
        · exact ⟨(-1, 0), by simp [rookMoves], by simp; omega⟩
    obtain ⟨q, hq, hc⟩ := ih (s + d) hnorm
    refine ⟨.cons ⟨d, hd⟩ q, hq, ?_⟩
    change 1 + q.cost = _
    rw [hc]
    push_cast
    ring

/-- **Coordinate distances on the grid with rook moves and with king moves.**

1. On the line with steps of cost $w \ge 0$, the least cost from $x$ to $0$ is $w |x|$.
2. With rook moves, the first coordinate is an abstraction into the line with steps of cost $1$
   with charge $1$ for the moves that keep the second coordinate and $0$ for the others; the
   second coordinate is one with the complementary charges; and the sum of the distances on the
   line from $x$ and from $y$ is the least cost from $(x, y)$, for all integers $x, y$.
3. With king moves, each coordinate is an abstraction into the line with steps of cost $1$ with
   charge $1$; the least cost from $(3, 3)$ is $3$; and the sum of the two coordinate distances at
   $(3, 3)$ is $6$.
4. With king moves, each coordinate is an abstraction into the line with steps of cost $1/2$ with
   charge $1/2$; the sum of these coordinate distances at $(3, 1)$ is $2$; the maximum of the
   coordinate distances on the line with steps of cost $1$ is $3$; and the least cost from
   $(3, 1)$ is $3$.

Source: derived here. -/
theorem grid_rook_and_king :
    (∀ (w : ℝ≥0) (x : ℤ), (lineProblem w).optimalCost x = ((w * x.natAbs : ℝ≥0) : ℝ≥0∞)) ∧
      (IsAbstraction (gridProblem rookMoves) (lineProblem 1) Prod.fst
          (fun _ d => if (d : ℤ × ℤ).2 = 0 then 1 else 0) ∧
        IsAbstraction (gridProblem rookMoves) (lineProblem 1) Prod.snd
          (fun _ d => if (d : ℤ × ℤ).2 = 0 then 0 else 1) ∧
        ∀ x y : ℤ, (lineProblem 1).optimalCost x + (lineProblem 1).optimalCost y =
          (gridProblem rookMoves).optimalCost (x, y)) ∧
      (IsAbstraction (gridProblem kingMoves) (lineProblem 1) Prod.fst (fun _ _ => 1) ∧
        IsAbstraction (gridProblem kingMoves) (lineProblem 1) Prod.snd (fun _ _ => 1) ∧
        (gridProblem kingMoves).optimalCost (3, 3) = 3 ∧
        (lineProblem 1).optimalCost 3 + (lineProblem 1).optimalCost 3 = 6) ∧
      (IsAbstraction (gridProblem kingMoves) (lineProblem (1 / 2)) Prod.fst (fun _ _ => 1 / 2) ∧
        IsAbstraction (gridProblem kingMoves) (lineProblem (1 / 2)) Prod.snd (fun _ _ => 1 / 2) ∧
        (lineProblem (1 / 2)).optimalCost 3 + (lineProblem (1 / 2)).optimalCost 1 = 2 ∧
        max ((lineProblem 1).optimalCost 3) ((lineProblem 1).optimalCost 1) = 3 ∧
        (gridProblem kingMoves).optimalCost (3, 1) = 3) := by
  have hrook1 : ∀ d ∈ rookMoves, |d.1| ≤ 1 := by
    intro d hd
    rw [mem_rookMoves] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hrook2 : ∀ d ∈ rookMoves, |d.2| ≤ 1 := by
    intro d hd
    rw [mem_rookMoves] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hking1 : ∀ d ∈ kingMoves, |d.1| ≤ 1 := fun d hd => hd.2.1
  have hking2 : ∀ d ∈ kingMoves, |d.2| ≤ 1 := fun d hd => hd.2.2
  have hR1 : IsAbstraction (gridProblem rookMoves) (lineProblem 1) Prod.fst
      (fun _ d => if (d : ℤ × ℤ).2 = 0 then 1 else 0) := by
    refine isAbstraction_fst hrook1 fun s d hd => ?_
    have hmem := d.2
    rw [mem_rookMoves] at hmem
    rcases hmem with h | h | h | h <;> simp [h] at hd ⊢
  have hR2 : IsAbstraction (gridProblem rookMoves) (lineProblem 1) Prod.snd
      (fun _ d => if (d : ℤ × ℤ).2 = 0 then 0 else 1) := by
    refine isAbstraction_snd hrook2 fun s d hd => ?_
    simp [hd]
  have hK1 : IsAbstraction (gridProblem kingMoves) (lineProblem 1) Prod.fst (fun _ _ => 1) :=
    isAbstraction_fst hking1 fun _ _ _ => le_rfl
  have hK2 : IsAbstraction (gridProblem kingMoves) (lineProblem 1) Prod.snd (fun _ _ => 1) :=
    isAbstraction_snd hking2 fun _ _ _ => le_rfl
  have hH1 : IsAbstraction (gridProblem kingMoves) (lineProblem (1 / 2)) Prod.fst
      (fun _ _ => 1 / 2) := isAbstraction_fst hking1 fun _ _ _ => le_rfl
  have hH2 : IsAbstraction (gridProblem kingMoves) (lineProblem (1 / 2)) Prod.snd
      (fun _ _ => 1 / 2) := isAbstraction_snd hking2 fun _ _ _ => le_rfl
  have hline := lineProblem_optimalCost
  -- The diagonal and horizontal king moves used below.
  have hdiag : ((-1, -1) : ℤ × ℤ) ∈ kingMoves := by simp [kingMoves]
  have hleft : ((-1, 0) : ℤ × ℤ) ∈ kingMoves := by simp [kingMoves]
  have hK33 : (gridProblem kingMoves).optimalCost (3, 3) = 3 := by
    refine le_antisymm ?_ ?_
    · let p : (gridProblem kingMoves).Plan (3, 3) :=
        .cons ⟨(-1, -1), hdiag⟩ (.cons ⟨(-1, -1), hdiag⟩ (.cons ⟨(-1, -1), hdiag⟩ (.nil _)))
      have hp : p.endState = (0, 0) := by simp [p, Problem.Plan.endState]
      calc _ ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hp⟩
        _ = 3 := by simp [p, Problem.Plan.cost]; norm_num
    · have h := (abstraction_admissible_consistent hK1 fun _ _ => le_rfl).2.2 (3, 3)
      rw [hline] at h
      simpa using h
  have hK31 : (gridProblem kingMoves).optimalCost (3, 1) = 3 := by
    refine le_antisymm ?_ ?_
    · let p : (gridProblem kingMoves).Plan (3, 1) :=
        .cons ⟨(-1, -1), hdiag⟩ (.cons ⟨(-1, 0), hleft⟩ (.cons ⟨(-1, 0), hleft⟩ (.nil _)))
      have hp : p.endState = (0, 0) := by simp [p, Problem.Plan.endState]
      calc _ ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hp⟩
        _ = 3 := by simp [p, Problem.Plan.cost]; norm_num
    · have h := (abstraction_admissible_consistent hK1 fun _ _ => le_rfl).2.2 (3, 1)
      rw [hline] at h
      simpa using h
  refine ⟨hline, ⟨hR1, hR2, fun x y => ?_⟩, ⟨hK1, hK2, hK33, ?_⟩, ⟨hH1, hH2, ?_, ?_, hK31⟩⟩
  · refine le_antisymm ?_ ?_
    · exact (add_abstraction_admissible_consistent hR1 hR2 fun s d => by
        split_ifs <;> simp).2 (x, y)
    · obtain ⟨p, hp, hc⟩ := exists_rook_plan (x.natAbs + y.natAbs) (x, y) rfl
      calc _ ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hp⟩
        _ = _ := by rw [hc, hline, hline]; push_cast; ring
  · rw [hline]
    norm_num
  · rw [hline, hline]
    norm_num
    have h2 : (3 / 2 : ℝ≥0) + 1 / 2 = 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    rw [← ENNReal.coe_add, h2]
    rfl
  · rw [hline, hline]
    norm_num

end Cslib.Planning.AbstractionHeuristics
