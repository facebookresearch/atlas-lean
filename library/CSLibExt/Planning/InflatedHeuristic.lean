/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch

/-!
# Tree search with w times an admissible heuristic

A search guided by a learned estimate of the remaining cost may overestimate it, by accident or
on purpose, to go faster. This module bounds how much worse the solution can be when the estimate
is `w ≥ 1` times an admissible heuristic, and shows that no smaller factor works.

The search is `aStarTree`, tree search that removes the open node of least `g + h s`, with `h` the
estimate and `g` the cost of the node's plan; states may be visited several times. The problem has
decidable equality of states, finitely many applicable actions at each state, listed in a fixed
order, step costs at least some `ε > 0`, and at least one solution from the start; the results
hold when the search may perform enough removals. For a state `s` let `h*(s)` be the optimal
remaining cost, infinite when `s` has no solution, and let `C*` be the optimal cost from the start.
The general bound is `aStarTree_cost_le_mul_add` in `CSLibExt.Planning.AStarTreeSearch`: if
`h s ≤ w h*(s) + δ` for every state `s`, with `w ≥ 1` and `δ ≥ 0`, the search returns a solution
of cost at most `w C* + δ`.

* `aStarTree_mul_cost_le`: with `w` times an admissible heuristic, `w ≥ 1`, it returns a solution
  of cost at most `w C*`. For `w = 1` the cost is at most `C*`, hence optimal, as no solution
  costs less than `C*`.
* `exists_aStarTree_mul_cost_eq`: no smaller factor works. For `1 ≤ c < w` the problem
  `trapProblem c η`, for a suitable `η`, has optimal cost `1` and an admissible heuristic with
  which the search with `w` times the heuristic returns a solution of cost `c`: a direct step of
  cost `c` to the goal looks better than a detour of cost `η` and then `1 - η`.

The bound `w C* + δ` itself is not attained when `w > 1` and the start is not a goal: after the root
is removed, the frontier node on an optimal path has `g > 0`, so its score is below `w C* + δ` (not
formalized). Nothing is said about the number of removed nodes.

## Proof outline

The bound is the general one with `δ = 0`. In the example, the search removes the start and then the
goal reached by the direct step, whose score `c` is below the score `η + w (1 - η)` of the other
child.

## References

* [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths* (Lemma 1, its corollary, and Theorem 1 with its proof, pp.
  102–103)][hart1968formal] (not read; unverified)
* I. Pohl, *Heuristic search viewed as path finding in a graph*, Artificial Intelligence 1, 1970
  (not read; unverified)
-/

set_option autoImplicit false

open scoped NNReal ENNReal

@[expose] public section

namespace Cslib.Planning.DeterministicSearch

open BestFirst

variable {State : Type*} (P : Problem State)

/-- **On a problem with a solution and step costs at least some $\varepsilon > 0$, tree search with
$w \ge 1$ times an admissible heuristic returns a solution of cost at most $w$ times the optimal
cost.** Let $P$ be a deterministic search problem with decidable equality of states and, at each
state, a fixed finite list of its applicable actions in a fixed order. Suppose that every step costs
at least some $\varepsilon > 0$, and that the initial state $s_0$ has a solution: a plan from $s_0$,
that is, a finite sequence of applicable actions, that ends at a goal. A plan costs the sum of its
step costs. Let $C^*$ be the optimal cost from $s_0$, the infimum of the costs of its solutions, and
for each state $s$ let $h^*(s)$ be the optimal cost from $s$, which is infinite when $s$ has no
solution. Let $h$ assign to each state $s$ a nonnegative real number $h(s) \le h^*(s)$, and let $w
\ge 1$ be a real number. A\* tree search with a heuristic $H$, which assigns a nonnegative real
number $H(s)$ to each state $s$, works on a frontier: a list of open nodes in insertion order, each
with a state $s$, a plan from $s_0$ to $s$ and the cost $g$ of that plan, scored by $g + H(s)$. It
starts with a frontier holding only $s_0$, with the empty plan and cost $0$. Each step removes a
node of least score, ties broken by earliest insertion, and returns its plan if its state is a goal;
otherwise it appends one child per applicable action, in the order of the actions, whose plan
extends the node's plan by that action and whose cost adds the cost of the action. Consider the
search with the heuristic $w\,h$. Then there are a solution from $s_0$ of cost at most $w C^*$ and a
natural number $N$ such that, whenever the search may perform at least $N$ removals, it returns that
solution with its cost.

Source: for $w = 1$, [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic
determination of minimum cost paths* (Lemma 1, its corollary, and Theorem 1 with its proof, pp.
102–103)][hart1968formal] (not read; unverified); for $w \ge 1$, the bound of weighted heuristic
search of I. Pohl, *Heuristic search viewed as path finding in a graph*, Artificial Intelligence 1,
1970 (not read; unverified). -/
theorem aStarTree_mul_cost_le [DecidableEq State] [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0}
    (hε : 0 < ε) (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a)
    (hsol : Nonempty (P.Solution P.initial)) (h : State → ℝ≥0)
    (hadm : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) {w : ℝ≥0} (hw : 1 ≤ w) :
    ∃ sol : P.Solution P.initial, (sol.1.cost : ℝ≥0∞) ≤ w * P.optimalCost P.initial ∧
      ∃ N : ℕ, ∀ fuel ≥ N, aStarTree P (fun s => w * h s) fuel = .success sol.1 sol.1.cost := by
  have hh : ∀ s, ((w * h s : ℝ≥0) : ℝ≥0∞) ≤ w * P.optimalCost s + 0 := fun s => by
    rw [add_zero, ENNReal.coe_mul]
    gcongr
    exact hadm s
  obtain ⟨sol, hsc, hrun⟩ := (aStarTree_cost_le_mul_add P hε hcost hsol _ hw hh).1
  exact ⟨sol, by simpa using hsc, hrun⟩

namespace InflatedHeuristic

/-- **A search problem in which a direct step looks better than a detour.** For nonnegative real
numbers $c$ and $\eta$, the deterministic search problem with the states $0$ (the start), $1$ and
$2$ (the goal), and two actions at each state, listed in the order $0$, $1$: at $0$, the action $0$
goes to the goal at cost $c$ and the action $1$ goes to $1$ at cost $\eta$; at $1$ and at $2$, both
actions go to the goal at cost $1 - \eta$, read as $0$ when $\eta > 1$.

Source: introduced here. -/
def trapProblem (c η : ℝ≥0) : Problem (Fin 3) where
  initial := 0
  Action _ := Fin 2
  step s a := if s = 0 ∧ a = 1 then 1 else 2
  goal s := s = 2
  goalDecidable := inferInstance
  stepCost s a := if s = 0 then (if a = 0 then c else η) else 1 - η

/-- **The actions of the search problem with a trap are listed in the order $0$, $1$.** At each of
the three states of the problem there are two actions, numbered $0$ and $1$.

Source: introduced here as notation. -/
instance (c η : ℝ≥0) (s : Fin 3) : FinEnum ((trapProblem c η).Action s) :=
  inferInstanceAs (FinEnum (Fin 2))

/-- **Heuristic of the search problem with a direct step and a detour.** For a nonnegative real
number $\eta$, the heuristic is $1 - \eta$, read as $0$ when $\eta > 1$, at the middle state $1$,
the exact cost from there to the goal, and $0$ at the start $0$ and at the goal $2$.

Source: introduced here. -/
def trapHeuristic (η : ℝ≥0) (s : Fin 3) : ℝ≥0 := if s = 1 then 1 - η else 0

-- A solution from a state other than the start and the goal costs at least `1 - η`.
private theorem one_sub_le_cost {c η : ℝ≥0} {s : Fin 3} (hs0 : s ≠ 0) (hs2 : s ≠ 2)
    (p : (trapProblem c η).Plan s) (hp : (trapProblem c η).goal p.endState) : 1 - η ≤ p.cost := by
  cases p with
  | nil => exact absurd hp hs2
  | cons a tail =>
    simp only [Problem.Plan.cost, trapProblem, hs0, ite_false]
    exact le_self_add

-- A solution from the start costs at least `1` when `c ≥ 1` and `η ≤ 1`.
private theorem one_le_cost {c η : ℝ≥0} (hc : 1 ≤ c) (hη : η ≤ 1)
    (p : (trapProblem c η).Plan 0) (hp : (trapProblem c η).goal p.endState) : 1 ≤ p.cost := by
  cases p with
  | nil => exact absurd hp (by simp [trapProblem, Problem.Plan.endState])
  | cons a tail =>
    obtain ⟨_ | _ | v, hv⟩ := a
    · change 1 ≤ c + tail.cost
      exact hc.trans le_self_add
    · change 1 ≤ η + tail.cost
      have := one_sub_le_cost (by change (1 : Fin 3) ≠ 0; decide)
        (by change (1 : Fin 3) ≠ 2; decide) tail hp
      calc (1 : ℝ≥0) = η + (1 - η) := (add_tsub_cancel_of_le hη).symm
        _ ≤ η + tail.cost := add_le_add le_rfl this
    · omega

/-- **In the problem where the start reaches the goal by a direct step of cost $c$ or by a detour of
two steps of costs $\eta$ and $1 - \eta$, if $1 \le c$, $0 < \eta < 1$ and $c < \eta + w(1 - \eta)$
for a real $w \ge 0$, A\* tree search with $w$ times the heuristic that is $1 - \eta$ in the middle
of the detour and $0$ elsewhere takes the direct step.** For real numbers $c$ and $0 \le \eta \le
1$, the deterministic search problem with the states $0$ (the start), $1$ and $2$ (the goal), and
two actions at each state, listed in the order $0$, $1$: at $0$, the action $0$ goes to the goal at
cost $c$ and the action $1$ goes to $1$ at cost $\eta$; at $1$ and at $2$, both actions go to the
goal at cost $1 - \eta$. Let the heuristic $h$ be $1 - \eta$ at the state $1$ and $0$ elsewhere, and
let $1 \le c$, $0 < \eta < 1$ and $c < \eta + w(1 - \eta)$ for a nonnegative real $w$. Then every
step costs at least some $\varepsilon > 0$, $h$ is at most the optimal cost from every state, the
optimal cost from the start is $1$, and whenever A\* tree search with the heuristic $w\,h$ may
perform at least $2$ removals, it returns the plan made of the action $0$ at the start, with its
cost $c$.

Source: derived here. -/
theorem aStarTree_trapProblem {c η w : ℝ≥0} (hc : 1 ≤ c) (hη0 : 0 < η) (hη1 : η < 1)
    (hcw : c < η + w * (1 - η)) :
    (∃ ε : ℝ≥0, 0 < ε ∧
      ∀ s (a : (trapProblem c η).Action s), ε ≤ (trapProblem c η).stepCost s a) ∧
    (∀ s, (trapHeuristic η s : ℝ≥0∞) ≤ (trapProblem c η).optimalCost s) ∧
    (trapProblem c η).optimalCost (trapProblem c η).initial = 1 ∧
    ∀ fuel ≥ 2, aStarTree (trapProblem c η) (fun s => w * trapHeuristic η s) fuel =
      .success (.cons (0 : Fin 2) (.nil _)) c := by
  refine ⟨⟨min (min c η) (1 - η), lt_min (lt_min (zero_lt_one.trans_le hc) hη0)
    (tsub_pos_of_lt hη1), fun s a => ?_⟩, fun s => ?_, ?_, ?_⟩
  · simp only [trapProblem]
    split_ifs
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  · by_cases hs : s = 1
    · subst hs
      refine le_iInf fun p => ?_
      simp only [trapHeuristic, ite_true]
      exact_mod_cast one_sub_le_cost (by decide) (by decide) p.1 p.2
    · simp [trapHeuristic, hs]
  · refine le_antisymm ?_ (le_iInf fun p => ?_)
    · refine (Problem.optimalCost_le
        ⟨.cons (1 : Fin 2) (.cons (0 : Fin 2) (.nil _)), rfl⟩).trans_eq ?_
      change ((η + ((1 - η) + 0) : ℝ≥0) : ℝ≥0∞) = 1
      rw [add_zero, add_tsub_cancel_of_le hη1.le, ENNReal.coe_one]
    · exact_mod_cast one_le_cost hc hη1.le p.1 p.2
  · intro fuel hfuel
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
    set P := trapProblem c η
    set score : Fin 3 → P.Plan P.initial → ℝ≥0 → ℝ≥0 := fun s _ g => g + w * trapHeuristic η s
    -- the first step expands the root, putting the goal first
    set child0 : Node P := ⟨2, fun tail => .cons (0 : Fin 2) tail, 0 + c⟩
    set child1 : Node P := ⟨1, fun tail => .cons (1 : Fin 2) tail, 0 + η⟩
    have h1 : Frontier.advance P score .tree (Frontier.initial P .tree) =
        .ok ⟨[child0, child1], []⟩ := rfl
    -- the second step selects the goal, whose score `c` is below `η + w (1 - η)`
    have hsc0 : score child0.state (child0.prefixPlan (.nil child0.state)) child0.cost = c := by
      change 0 + c + w * trapHeuristic η 2 = c
      simp [trapHeuristic]
    have hsc1 : score child1.state (child1.prefixPlan (.nil child1.state)) child1.cost =
        η + w * (1 - η) := by
      change 0 + η + w * trapHeuristic η 1 = η + w * (1 - η)
      simp [trapHeuristic]
    have hsel : Frontier.select P score [child0, child1] = some 0 := by
      let key (n : Node P) (i : ℕ) := toLex (score n.state (n.prefixPlan (.nil n.state)) n.cost, i)
      change some (ofLex (min (key child0 0) (key child1 1))).2 = some 0
      have hle : key child0 0 ≤ key child1 1 := by
        unfold key
        rw [hsc0, hsc1]
        exact Prod.Lex.toLex_le_toLex.2 (.inl hcw)
      rw [min_eq_left hle]
      rfl
    have h2 : Frontier.advance P score .tree ⟨[child0, child1], []⟩ =
        .error (.success (.cons (0 : Fin 2) (.nil _)) (0 + c)) := by
      simp only [Frontier.advance, hsel]
      rfl
    change run P score .tree (k + 2) (Frontier.initial P .tree) = _
    simp only [run, h1, h2, zero_add]
    rfl

/-- **No smaller factor works: for every $w > 1$ and $1 \le c < w$ there is a problem of optimal
cost $1$ with an admissible heuristic in which the search with $w$ times the heuristic returns a
solution of cost $c$.** Let $c$ and $w$ be real numbers with $1 \le c < w$. For $0 < \eta < 1$
consider the deterministic search problem with three states, the start $s_0$, a middle state $m$
and the goal $t$, and two actions at each state, listed in a fixed order: at $s_0$ the first action
goes to $t$ at cost $c$ and the second goes to $m$ at cost $\eta$; at $m$ and at $t$ both actions
go to $t$ at cost $1 - \eta$. Let $h(m) = 1 - \eta$ and $h(s_0) = h(t) = 0$. A\* tree search with a
heuristic $H$, which assigns a nonnegative real number $H(s)$ to each state $s$, works on a
frontier: a list of open nodes in insertion order, each with a state $s$, a plan from $s_0$ to $s$
and the cost $g$ of that plan, scored by $g + H(s)$. It starts with a frontier holding only $s_0$,
with the empty plan and cost $0$. Each step removes a node of least score, ties broken by earliest
insertion, and returns its plan if its state is a goal; otherwise it appends one child per
applicable action, in the order of the actions, whose plan extends the node's plan by that action
and whose cost adds the cost of the action. For each state $s$ let $h^*(s)$ be the optimal cost
from $s$, the infimum of the costs of the plans from $s$ that end at the goal, and let
$C^* = h^*(s_0)$. Then there is $\eta$ with $0 < \eta < 1$ such that:

1. every step costs at least some $\varepsilon > 0$;
2. $h(s) \le h^*(s)$ for every state $s$;
3. $C^* = 1$;
4. whenever the search with the heuristic $w\,h$ may perform at least $2$ removals, it returns
   the plan made of the first action at $s_0$, with its cost $c$.

Source: derived here. -/
theorem exists_aStarTree_mul_cost_eq {c w : ℝ≥0} (hc : 1 ≤ c) (hcw : c < w) :
    ∃ η : ℝ≥0, 0 < η ∧ η < 1 ∧
      (∃ ε : ℝ≥0, 0 < ε ∧
        ∀ s (a : (trapProblem c η).Action s), ε ≤ (trapProblem c η).stepCost s a) ∧
      (∀ s, (trapHeuristic η s : ℝ≥0∞) ≤ (trapProblem c η).optimalCost s) ∧
      (trapProblem c η).optimalCost (trapProblem c η).initial = 1 ∧
      ∀ fuel ≥ 2, aStarTree (trapProblem c η) (fun s => w * trapHeuristic η s) fuel =
        .success (.cons (0 : Fin 2) (.nil _)) c := by
  have hw : 1 < w := hc.trans_lt hcw
  -- `η = (w - c) / (2 (w - 1))` makes the detour look worse than the direct step
  set η : ℝ≥0 := (w - c) / (2 * (w - 1)) with hη
  have hcw' : (c : ℝ) < w := NNReal.coe_lt_coe.2 hcw
  have hw' : (1 : ℝ) < w := by exact_mod_cast hw
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hηr : (η : ℝ) * (2 * ((w : ℝ) - 1)) = (w : ℝ) - c := by
    rw [hη, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hcw.le, NNReal.coe_sub hw.le,
      NNReal.coe_one, NNReal.coe_ofNat, div_mul_cancel₀]
    have : (0 : ℝ) < 2 * ((w : ℝ) - 1) := by linarith
    exact this.ne'
  have hη0 : 0 < η := by
    rw [← NNReal.coe_pos]
    nlinarith
  have hη1 : η < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    nlinarith
  have hcη : c < η + w * (1 - η) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hη1.le,
      NNReal.coe_one]
    nlinarith
  exact ⟨η, hη0, hη1, aStarTree_trapProblem hc hη0 hη1 hcη⟩

end InflatedHeuristic

end Cslib.Planning.DeterministicSearch
