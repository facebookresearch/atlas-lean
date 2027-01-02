/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.BestFirstSearch
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import CSLibExt.Planning.IterativeDeepening
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A* tree search is optimal under an admissible heuristic

A* tree search is the generic best-first search `bestFirst` in tree mode, scoring a node with
state `s` and path cost `g` by `g + h s` for a heuristic `h : State → ℝ≥0`.

## Main definitions

* `aStarTree`: A* tree search with a heuristic and a fuel bound.

## Main results

* `aStarTree_cost_le_mul_add`: let a deterministic search problem have decidable equality of
  states, finitely many applicable actions at each state, listed in a fixed order, steps that all
  cost at least some `ε > 0`, and an initial state with a solution and optimal cost `C*`, and let
  `h s ≤ w * Problem.optimalCost s + δ` for every state `s`, with `w ≥ 1` and `δ ≥ 0`. Then with
  enough fuel A* tree search returns a solution of cost at most `w * C* + δ`, and every node it
  selects from a frontier it reaches has `g + h s ≤ w * C* + δ`.
* `aStarTree_optimal`: let a deterministic search problem have decidable equality of states,
  finitely many applicable actions at each state, listed in a fixed order, steps that all cost at
  least some `ε > 0`, and an initial state with a solution, and let `h s ≤ Problem.optimalCost s`
  for every state `s`. Then with enough fuel A* tree search returns a solution of optimal cost
  `C*`, every node it selects from a frontier it reaches has `g + h s ≤ C*`, only finitely many
  plans from the initial state cost at most `C*`, and `h` vanishes at goals.

## Implementation notes

The proof of `aStarTree_cost_le_mul_add` follows Hart, Nilsson and Raphael, with the budget
`w * C* + δ` in place of `C*`. Every frontier the search reaches holds a node on an optimal path
(their Lemma 1 and its corollary), of cost `g` and with a remaining plan of cost `q`, so
`g + q = C*`. Its score is `g + h s ≤ g + (w * q + δ) ≤ w * (g + q) + δ = w * C* + δ`, so the node
of least score has score at most the budget, and a goal selected that way has cost at most the
budget. Termination uses a potential: the sum, over the open nodes, of the number of plans from the
node's state whose cost added to the node's cost is at most the budget. Expanding a node of cost at
most the budget lowers it by exactly one. Cost-bounded plans are finite because a plan with `k`
steps costs at least `k * ε` and, with finitely many actions at each state, the plans with at most
`k` steps are finitely many.

`aStarTree_optimal` takes `w = 1` and `δ = 0`: the solution returned costs at most `C*`, hence
exactly `C*`, as no solution costs less.

## References

* [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths*][hart1968formal]
* I. Pohl, *Heuristic search viewed as path finding in a graph*, Artificial Intelligence 1, 1970
  (not read; unverified)
* L. R. Harris, *The heuristic search under conditions of error*, Artificial Intelligence 5, 1974
  (not read; unverified)
-/

set_option autoImplicit false

open scoped NNReal ENNReal

@[expose] public section

namespace Cslib.Planning.DeterministicSearch

variable {State : Type*} (P : Problem State)

/-- **A\* tree search.** Let $P$ be a deterministic search problem with decidable equality of
states and, at each state, a fixed finite list of its applicable actions in a fixed order. Let $h$
assign a nonnegative real number $h(s)$ to each state $s$, and let $N$ be a natural number, the
fuel. A\* tree search starts with a frontier holding only the initial state, with the empty plan
and path cost $0$, and performs at most $N$ removals. Each removes an open node of least score
$g + h(s)$, where $s$ is the node's state and $g$ the cost of its plan, ties broken by earliest
insertion. If $s$ is a goal, the search returns the node's plan and its cost $g$. Otherwise it
appends, in the order of the actions, one child per applicable action $a$: its state is the one
that $a$ leads to, its plan is the node's plan followed by $a$, and its cost is $g$ plus the cost
of $a$. No record of the states already reached is kept. The search fails when it finds the
frontier empty, and reports exhaustion when it has spent its fuel with a nonempty frontier.

Source: introduced here, for the search algorithm A\* of [P. E. Hart, N. J. Nilsson and
B. Raphael, *A formal basis for the heuristic determination of minimum cost paths*
(Section II-A, p. 102)][hart1968formal], which is stated there for graph search: an open node of
least estimate is selected, ties resolved in favour of goals, and closed nodes are reopened when
their estimate decreases. -/
noncomputable def aStarTree [DecidableEq State] [∀ s, FinEnum (P.Action s)] (h : State → ℝ≥0)
    (fuel : ℕ) : BestFirst.Outcome P :=
  bestFirst P (fun s _ g => g + h s) .tree fuel

end Cslib.Planning.DeterministicSearch

end

namespace Cslib.Planning.DeterministicSearch.AStarTree

open Cslib.Planning.DeterministicSearch
open Cslib.Planning.DeterministicSearch.BestFirst

variable {State : Type*} {P : Problem State}

/-! ### Cost-bounded plans are finite -/

-- A plan with `k` steps costs at least `k * ε` when every step costs at least `ε`.
private theorem length_mul_le_cost {ε : ℝ≥0} (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a)
    {s : State} (q : P.Plan s) : (q.length : ℝ≥0) * ε ≤ q.cost := by
  induction q with
  | nil s => simp [Problem.Plan.length, Problem.Plan.cost]
  | cons a tail ih =>
    simp only [Problem.Plan.length, Problem.Plan.cost, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm (P.stepCost _ a)]
    exact add_le_add ih (hcost _ a)

-- Every plan with at most `L` steps, listed through the action enumerations.
private def plansUpTo [∀ s, FinEnum (P.Action s)] : ℕ → (s : State) → List (P.Plan s)
  | 0, s => [.nil s]
  | L + 1, s => .nil s :: (FinEnum.toList (P.Action s)).flatMap fun a =>
      (plansUpTo L (P.step s a)).map (.cons a)

private theorem mem_plansUpTo [∀ s, FinEnum (P.Action s)] {s : State} (q : P.Plan s) {L : ℕ}
    (hq : q.length ≤ L) : q ∈ plansUpTo L s := by
  induction q generalizing L with
  | nil s => cases L <;> simp [plansUpTo]
  | cons a tail ih =>
    cases L with
    | zero => simp [Problem.Plan.length] at hq
    | succ L =>
      simp only [plansUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨a, FinEnum.mem_toList a, tail,
        ih (by simpa [Problem.Plan.length] using hq), rfl⟩

private theorem finite_cost_le [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) (s : State) (B : ℝ≥0) :
    {q : P.Plan s | q.cost ≤ B}.Finite := by
  refine (plansUpTo ⌊B / ε⌋₊ s).finite_toSet.subset fun q hq => mem_plansUpTo q ?_
  apply Nat.le_floor
  rw [le_div_iff₀ hε]
  exact (length_mul_le_cost hcost q).trans hq

-- With finitely many cost-bounded plans, a solution of least cost exists.
private theorem exists_optimal [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) (sol : P.Solution P.initial) :
    ∃ opt : P.Solution P.initial, ∀ other : P.Solution P.initial, opt.1.cost ≤ other.1.cost := by
  let S : Set (P.Plan P.initial) := {p | P.goal p.endState ∧ p.cost ≤ sol.1.cost}
  have hS : S.Finite := (finite_cost_le hε hcost _ sol.1.cost).subset fun p hp => hp.2
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun p => p.cost) hS ⟨sol.1, sol.2, le_rfl⟩
  refine ⟨⟨p, hpS.1⟩, fun other => ?_⟩
  by_cases h : other.1.cost ≤ sol.1.cost
  · exact hmin other.1 ⟨other.2, h⟩
  · exact hpS.2.trans (le_of_lt (not_le.mp h))

private theorem optimalCost_eq {opt : P.Solution P.initial}
    (hopt : ∀ other : P.Solution P.initial, opt.1.cost ≤ other.1.cost) :
    P.optimalCost P.initial = opt.1.cost :=
  le_antisymm (Problem.optimalCost_le opt) (le_iInf fun other => ENNReal.coe_le_coe.2 (hopt other))

/-! ### Nodes, children and the search step in tree mode -/

-- The node's recorded prefix extends a suffix by the node's cost and keeps the suffix's endpoint.
private abbrev WF (n : Node P) : Prop :=
  ∀ tail : P.Plan n.state,
    (n.prefixPlan tail).cost = n.cost + tail.cost ∧ (n.prefixPlan tail).endState = tail.endState

-- The children that expanding `n` appends, one per action in enumeration order.
private noncomputable def children [∀ s, FinEnum (P.Action s)] (n : Node P) : List (Node P) :=
  (FinEnum.toList (P.Action n.state)).map fun a =>
    ⟨P.step n.state a, fun tail => n.prefixPlan (.cons a tail), n.cost + P.stepCost n.state a⟩

private theorem wf_root : WF (⟨P.initial, id, 0⟩ : Node P) :=
  fun tail => ⟨by simp, rfl⟩

private theorem wf_of_mem_children [∀ s, FinEnum (P.Action s)] {n c : Node P} (hn : WF n)
    (hc : c ∈ children n) : WF c := by
  simp only [children, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  intro tail
  obtain ⟨h1, h2⟩ := hn (.cons a tail)
  refine ⟨?_, h2⟩
  rw [h1]
  simp only [Problem.Plan.cost, add_assoc]

private theorem foldl_enqueue_tree_openNodes [DecidableEq State] (l : List (Node P))
    (F : Frontier P) : (l.foldl (Frontier.enqueue P .tree) F).openNodes = F.openNodes ++ l := by
  induction l generalizing F with
  | nil => simp
  | cons c l ih =>
    obtain ⟨nodes, reached⟩ := F
    rw [List.foldl_cons, ih, Frontier.enqueue_tree]
    simp

private theorem expand_tree_openNodes [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (F : Frontier P) (n : Node P) :
    (Frontier.expand P .tree F n).openNodes = F.openNodes ++ children n := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨s, b, g⟩ := n
  rw [Frontier.expand_eq, foldl_enqueue_tree_openNodes]
  rfl

private theorem select_eq_none_iff {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (nodes : List (Node P)) :
    Frontier.select P score nodes = none ↔ nodes = [] := by
  rw [Frontier.select_eq, Option.map_eq_none_iff, List.min?_eq_none_iff, List.map_eq_nil_iff,
    List.zipIdx_eq_nil_iff]

-- The selected index holds a node whose score is least among the open nodes.
private theorem select_spec {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (Node P)} {i : ℕ}
    (hi : Frontier.select P score nodes = some i) :
    ∃ n, nodes[i]? = some n ∧ ∀ m ∈ nodes,
      score n.state (n.prefixPlan (.nil n.state)) n.cost ≤
        score m.state (m.prefixPlan (.nil m.state)) m.cost := by
  rw [Frontier.select_eq, Option.map_eq_some_iff] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  have hle : ∀ x ∈ (nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, i) =>
      (toLex (score s (buildPlan (.nil s)) g, i) : Score ×ₗ ℕ)), k ≤ x :=
    (List.le_min?_iff hk).1 (le_refl k)
  have hmem := List.min?_mem hk
  rw [List.mem_map] at hmem
  obtain ⟨⟨⟨s, b, g⟩, j⟩, hx, rfl⟩ := hmem
  refine ⟨⟨s, b, g⟩, List.mem_zipIdx_iff_getElem?.1 hx, fun m hm => ?_⟩
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hm
  have hm' : (m, j') ∈ nodes.zipIdx := List.mem_zipIdx_iff_getElem?.2 hj'
  have hkm := hle _ (List.mem_map_of_mem hm')
  obtain ⟨s', b', g'⟩ := m
  exact (Prod.Lex.toLex_le_toLex'.1 hkm).1

/-! ### The invariant -/

-- `n` lies on a path to a goal whose total cost is `C`.
private abbrev OnPath (C : ℝ≥0) (n : Node P) : Prop :=
  ∃ q : P.Plan n.state, P.goal q.endState ∧ n.cost + q.cost = C

private abbrev Inv (C : ℝ≥0) (nodes : List (Node P)) : Prop :=
  (∀ n ∈ nodes, WF n) ∧ ∃ n ∈ nodes, OnPath C n

-- If `w ≥ 1` and `h s ≤ w h*(s) + δ` for every state `s`, with `h*(s)` the optimal cost from `s`,
-- a node on a path of cost `C` to a goal has score at most `w C + δ`.
private theorem score_le_of_onPath {h : State → ℝ≥0} {w δ : ℝ≥0} (hw : 1 ≤ w)
    (hh : ∀ s, (h s : ℝ≥0∞) ≤ w * P.optimalCost s + δ) {C : ℝ≥0} {n : Node P}
    (hn : OnPath C n) : n.cost + h n.state ≤ w * C + δ := by
  obtain ⟨q, hq, hC⟩ := hn
  have hh' : h n.state ≤ w * q.cost + δ := by
    have hq' := Problem.optimalCost_le (P := P) ⟨q, hq⟩
    have := (hh n.state).trans (by gcongr : w * P.optimalCost n.state + δ ≤ w * q.cost + δ)
    exact_mod_cast this
  have hg : n.cost ≤ w * n.cost := le_mul_of_one_le_left bot_le hw
  rw [← hC, mul_add]
  calc n.cost + h n.state ≤ w * n.cost + (w * q.cost + δ) := add_le_add hg hh'
    _ = w * n.cost + w * q.cost + δ := (add_assoc _ _ _).symm

-- If `w ≥ 1` and `h s ≤ w h*(s) + δ` for every state `s`, with `h*(s)` the optimal cost from `s`,
-- the node selected from open nodes satisfying the invariant for `C` has score at most `w C + δ`.
private theorem selected_score_le {h : State → ℝ≥0} {w δ : ℝ≥0} (hw : 1 ≤ w)
    (hh : ∀ s, (h s : ℝ≥0∞) ≤ w * P.optimalCost s + δ) {C : ℝ≥0} {nodes : List (Node P)}
    (hinv : Inv C nodes) {i : ℕ} {m : Node P}
    (hi : Frontier.select P (fun s _ g => g + h s) nodes = some i) (hm : nodes[i]? = some m) :
    m.cost + h m.state ≤ w * C + δ := by
  obtain ⟨n, hn, hmin⟩ := select_spec (fun s _ g => g + h s) hi
  have hnm : n = m := Option.some.inj (hn.symm.trans hm)
  subst hnm
  obtain ⟨-, k, hk, hpath⟩ := hinv
  exact (hmin k hk).trans (score_le_of_onPath hw hh hpath)

-- Removing a non-goal node and appending its children keeps the invariant.
private theorem inv_step [∀ s, FinEnum (P.Action s)] {C : ℝ≥0} {nodes : List (Node P)}
    (hinv : Inv C nodes) {i : ℕ} {m : Node P} (hm : nodes[i]? = some m)
    (hgoal : ¬ P.goal m.state) : Inv C (nodes.eraseIdx i ++ children m) := by
  obtain ⟨hwf, n, hn, hpath⟩ := hinv
  have hwfm : WF m := hwf m (List.mem_of_getElem? hm)
  refine ⟨fun c hc => ?_, ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hwf c (List.mem_of_mem_eraseIdx hc)
    · exact wf_of_mem_children hwfm hc
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hn
    by_cases hji : j = i
    · subst hji
      have hnm : n = m := Option.some.inj (hj.symm.trans hm)
      subst hnm
      obtain ⟨s, b, g⟩ := n
      obtain ⟨q, hq, hC⟩ := hpath
      cases q with
      | nil => exact absurd hq hgoal
      | cons a tail =>
        refine ⟨⟨P.step s a, fun t => b (.cons a t), g + P.stepCost s a⟩,
          List.mem_append_right _ ?_, tail, hq, ?_⟩
        · simp only [children, List.mem_map]
          exact ⟨a, FinEnum.mem_toList a, rfl⟩
        · rw [← hC]
          simp only [Problem.Plan.cost, add_assoc]
    · exact ⟨n, List.mem_append_left _ (List.mem_eraseIdx_iff_getElem?.2 ⟨j, hji, hj⟩), hpath⟩

/-! ### One step of the search -/

section Step

variable [DecidableEq State] [∀ s, FinEnum (P.Action s)]

private theorem advance_of_nil {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (reached : List (State × ℝ≥0 × Bool)) :
    Frontier.advance P score .tree ⟨[], reached⟩ = .error .failure := by
  rw [Frontier.advance_eq]
  rfl

private theorem advance_of_goal {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {i : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some i) (hm : nodes[i]? = some m)
    (hgoal : P.goal m.state) :
    Frontier.advance P score .tree ⟨nodes, reached⟩ =
      .error (.success (m.prefixPlan (.nil m.state)) m.cost) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_left hgoal

private theorem advance_of_not_goal {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {i : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some i) (hm : nodes[i]? = some m)
    (hgoal : ¬ P.goal m.state) :
    Frontier.advance P score .tree ⟨nodes, reached⟩ =
      .ok (Frontier.expand P .tree ⟨nodes.eraseIdx i, reached⟩ m) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_right hgoal

end Step

/-! ### The potential -/

-- Plans from the node's state whose cost added to the node's cost is at most `C`.
private noncomputable def count (C : ℝ≥0) (n : Node P) : ℕ :=
  Nat.card {q : P.Plan n.state // n.cost + q.cost ≤ C}

private noncomputable def potential (C : ℝ≥0) (nodes : List (Node P)) : ℕ :=
  (nodes.map (count C)).sum

-- Plans from `s` within budget: the empty plan, or a first action followed by a plan within the
-- remaining budget.
private def planEquiv (s : State) (g C : ℝ≥0) (hg : g ≤ C) :
    {q : P.Plan s // g + q.cost ≤ C} ≃
      Option (Σ a : P.Action s, {q : P.Plan (P.step s a) // g + P.stepCost s a + q.cost ≤ C})
    where
  toFun q := match q with
    | ⟨.nil _, _⟩ => none
    | ⟨.cons a tail, hq⟩ => some ⟨a, tail, by simpa [Problem.Plan.cost, add_assoc] using hq⟩
  invFun o := match o with
    | none => ⟨.nil s, by simpa [Problem.Plan.cost] using hg⟩
    | some ⟨a, tail, hq⟩ => ⟨.cons a tail, by simpa [Problem.Plan.cost, add_assoc] using hq⟩
  left_inv q := by
    obtain ⟨q, hq⟩ := q
    cases q <;> rfl
  right_inv o := by
    rcases o with _ | ⟨a, tail, hq⟩ <;> rfl

private theorem count_eq [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) {C : ℝ≥0} {n : Node P}
    (hn : n.cost ≤ C) : count C n = 1 + ((children n).map (count C)).sum := by
  classical
  have hfin : ∀ (s : State) (g : ℝ≥0), Finite {q : P.Plan s // g + q.cost ≤ C} := fun s g =>
    have hS : {q : P.Plan s | g + q.cost ≤ C}.Finite :=
      (finite_cost_le hε hcost s C).subset fun q (hq : g + q.cost ≤ C) =>
        show q.cost ≤ C from le_trans le_add_self hq
    hS.to_subtype
  have hsum : ((children n).map (count C)).sum =
      ∑ a, Nat.card
        {q : P.Plan (P.step n.state a) // n.cost + P.stepCost n.state a + q.cost ≤ C} := by
    simp only [children, List.map_map]
    rw [← List.sum_toFinset _ FinEnum.nodup_toList]
    refine Finset.sum_congr ?_ fun a _ => rfl
    ext a
    simp [FinEnum.mem_toList]
  rw [count, Nat.card_congr (planEquiv n.state n.cost C hn), Finite.card_option, Nat.card_sigma,
    hsum]
  exact Nat.add_comm _ _

private theorem potential_step [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) {C : ℝ≥0} {nodes : List (Node P)}
    {i : ℕ} {m : Node P} (hm : nodes[i]? = some m) (hmC : m.cost ≤ C) :
    potential C (nodes.eraseIdx i ++ children m) + 1 = potential C nodes := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  have h₁ := List.CommMonoid.add_sum_eraseIdx (l := nodes.map (count C)) (i := i)
    (by simpa using hlt)
  have h₂ := count_eq hε hcost hmC
  rw [List.eraseIdx_map, List.getElem_map] at h₁
  simp only [potential, List.map_append, List.sum_append]
  omega

/-! ### Termination and the reached frontiers -/

section Run

variable [DecidableEq State] [∀ s, FinEnum (P.Action s)]

private theorem run_succ_of_success {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) {p : P.Plan P.initial}
    {c : ℝ≥0} :
    ∀ (fuel : ℕ) (F : Frontier P), run P score mode fuel F = .success p c →
      run P score mode (fuel + 1) F = .success p c
  | 0, ⟨nodes, reached⟩, h => by
    rw [run_zero] at h
    split_ifs at h
  | fuel + 1, F, h => by
    rw [run_succ] at h ⊢
    cases hF : Frontier.advance P score mode F with
    | error r =>
      rw [hF] at h
      exact h
    | ok F' =>
      rw [hF] at h
      exact run_succ_of_success score mode fuel F' h

private theorem run_of_le_of_success {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) {p : P.Plan P.initial}
    {c : ℝ≥0} {N : ℕ} {F : Frontier P} (h : run P score mode N F = .success p c) {fuel : ℕ}
    (hfuel : N ≤ fuel) : run P score mode fuel F = .success p c := by
  induction fuel, hfuel using Nat.le_induction with
  | base => exact h
  | succ fuel _ ih => exact run_succ_of_success score mode fuel F ih

-- Let every step cost at least `ε > 0`, let `w ≥ 1`, and let `h s ≤ w h*(s) + δ` for every state
-- `s`, with `h*(s)` the optimal cost from `s`. From a frontier satisfying the invariant for `C`,
-- with the potential for the budget `w C + δ` below the fuel, the search succeeds with a goal of
-- cost at most `w C + δ`.
private theorem run_success {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) {h : State → ℝ≥0} {w δ : ℝ≥0}
    (hw : 1 ≤ w) (hh : ∀ s, (h s : ℝ≥0∞) ≤ w * P.optimalCost s + δ) {C : ℝ≥0} :
    ∀ (fuel : ℕ) (F : Frontier P), Inv C F.openNodes → potential (w * C + δ) F.openNodes < fuel →
      ∃ p : P.Plan P.initial, P.goal p.endState ∧ p.cost ≤ w * C + δ ∧
        run P (fun s _ g => g + h s) .tree fuel F = .success p p.cost
  | 0, _, _, hpot => absurd hpot (Nat.not_lt_zero _)
  | fuel + 1, ⟨nodes, reached⟩, hinv, hpot => by
    change Inv C nodes at hinv
    change potential (w * C + δ) nodes < fuel + 1 at hpot
    have hne : nodes ≠ [] := by
      obtain ⟨-, n, hn, -⟩ := hinv
      exact List.ne_nil_of_mem hn
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1
      (mt (select_eq_none_iff (fun s _ g => g + h s) nodes).1 hne)
    obtain ⟨m, hm, -⟩ := select_spec (fun s _ g => g + h s) hi
    have hmB : m.cost ≤ w * C + δ := le_trans le_self_add (selected_score_le hw hh hinv hi hm)
    rw [run_succ]
    by_cases hgoal : P.goal m.state
    · rw [advance_of_goal _ reached hi hm hgoal]
      obtain ⟨hcostm, hend⟩ := hinv.1 m (List.mem_of_getElem? hm) (.nil m.state)
      have hcm : (m.prefixPlan (.nil m.state)).cost = m.cost := by
        simpa [Problem.Plan.cost] using hcostm
      have hgoal' : P.goal (m.prefixPlan (.nil m.state)).endState := by
        rw [hend]
        exact hgoal
      exact ⟨m.prefixPlan (.nil m.state), hgoal', hcm ▸ hmB, by rw [hcm]⟩
    · rw [advance_of_not_goal _ reached hi hm hgoal]
      have hpot' := potential_step hε hcost hm hmB
      refine run_success hε hcost hw hh fuel _ ?_ ?_
      · rw [expand_tree_openNodes]
        exact inv_step hinv hm hgoal
      · rw [expand_tree_openNodes]
        change potential (w * C + δ) (nodes.eraseIdx i ++ children m) < fuel
        omega

-- Every frontier the search reaches satisfies the invariant.
private theorem inv_of_reach {h : State → ℝ≥0} {C : ℝ≥0} {F : Frontier P}
    (hF : Relation.ReflTransGen
      (fun F F' => Frontier.advance P (fun s _ g => g + h s) .tree F = .ok F')
      (Frontier.initial P .tree) F)
    (hinit : Inv C (Frontier.initial P .tree).openNodes) : Inv C F.openNodes := by
  induction hF with
  | refl => exact hinit
  | @tail F₁ F₂ _ hstep ih =>
    obtain ⟨nodes, reached⟩ := F₁
    change Inv C nodes at ih
    have hne : nodes ≠ [] := by
      rintro rfl
      rw [advance_of_nil] at hstep
      cases hstep
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1
      (mt (select_eq_none_iff (fun s _ g => g + h s) nodes).1 hne)
    obtain ⟨m, hm, -⟩ := select_spec (fun s _ g => g + h s) hi
    by_cases hgoal : P.goal m.state
    · rw [advance_of_goal _ reached hi hm hgoal] at hstep
      cases hstep
    · rw [advance_of_not_goal _ reached hi hm hgoal] at hstep
      cases hstep
      rw [expand_tree_openNodes]
      exact inv_step ih hm hgoal

end Run

end Cslib.Planning.DeterministicSearch.AStarTree

public section

namespace Cslib.Planning.DeterministicSearch

open BestFirst AStarTree

variable {State : Type*} (P : Problem State)

/-- **On a problem with a solution and step costs at least some $\varepsilon > 0$, if a heuristic
never exceeds $w \ge 1$ times the optimal remaining cost plus $\delta \ge 0$, tree search in the
order of cost plus heuristic returns a solution of cost at most $w$ times the optimal cost plus
$\delta$.** Let $P$ be a deterministic search problem with decidable equality of states and, at each
state, a fixed finite list of its applicable actions in a fixed order. Suppose that every step costs
at least some $\varepsilon > 0$, and that the initial state $s_0$ has a solution: a plan from $s_0$,
that is, a finite sequence of applicable actions, that ends at a goal. A plan costs the sum of its
step costs. Let $C^*$ be the optimal cost from $s_0$, the infimum of the costs of its solutions, and
for each state $s$ let $h^*(s)$ be the optimal cost from $s$, which is infinite when $s$ has no
solution. Let $w \ge 1$ and $\delta \ge 0$ be real numbers, and let $h$ assign to each state $s$ a
nonnegative real number with $h(s) \le w\,h^*(s) + \delta$, a condition that holds whenever $h^*(s)$
is infinite. A\* tree search with a heuristic $H$, which assigns a nonnegative real number $H(s)$ to
each state $s$, works on a frontier: a list of open nodes in insertion order, each with a state $s$,
a plan from $s_0$ to $s$ and the cost $g$ of that plan, scored by $g + H(s)$. It starts with a
frontier holding only $s_0$, with the empty plan and cost $0$. Each step removes a node of least
score, ties broken by earliest insertion, and returns its plan if its state is a goal; otherwise it
appends one child per applicable action, in the order of the actions, whose plan extends the node's
plan by that action and whose cost adds the cost of the action. Consider the search with the
heuristic $h$. Then:

1. there are a solution from $s_0$ of cost at most $w C^* + \delta$ and a natural number $N$
   such that, whenever the search may perform at least $N$ removals, it returns that solution
   with its cost;
2. in every frontier obtained from the initial one by search steps, each removing a node whose
   state is not a goal and appending its children, the node that the next search step removes
   has $g + h(s) \le w C^* + \delta$.

Source: for $w = 1$ and $\delta = 0$, [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for
the heuristic determination of minimum cost paths* (Lemma 1, its corollary, and Theorem 1 with its
proof, pp. 102–103)][hart1968formal] (not read; unverified); for $\delta = 0$, the bound $w C^*$ for
a heuristic at most $w$ times the optimal cost to the goal is the bound of weighted heuristic search
of I. Pohl, *Heuristic search viewed as path finding in a graph*, Artificial Intelligence 1, 1970
(not read; unverified); for $w = 1$, the bound $C^* + \delta$ for a heuristic at most $\delta$ above
the optimal cost to the goal is in L. R. Harris, *The heuristic search under conditions of error*,
Artificial Intelligence 5, 1974 (not read; unverified). Derived here: the bound and item 2 for $w$
and $\delta$ together, with their proofs. -/
theorem aStarTree_cost_le_mul_add [DecidableEq State] [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0}
    (hε : 0 < ε) (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a)
    (hsol : Nonempty (P.Solution P.initial)) (h : State → ℝ≥0) {w δ : ℝ≥0} (hw : 1 ≤ w)
    (hh : ∀ s, (h s : ℝ≥0∞) ≤ w * P.optimalCost s + δ) :
    (∃ sol : P.Solution P.initial, (sol.1.cost : ℝ≥0∞) ≤ w * P.optimalCost P.initial + δ ∧
      ∃ N : ℕ, ∀ fuel ≥ N, aStarTree P h fuel = .success sol.1 sol.1.cost) ∧
    ∀ F : Frontier P,
      Relation.ReflTransGen
        (fun F F' => Frontier.advance P (fun s _ g => g + h s) .tree F = .ok F')
        (Frontier.initial P .tree) F →
      ∀ (i : ℕ) (n : Node P), Frontier.select P (fun s _ g => g + h s) F.openNodes = some i →
        F.openNodes[i]? = some n →
          ((n.cost + h n.state : ℝ≥0) : ℝ≥0∞) ≤ w * P.optimalCost P.initial + δ := by
  obtain ⟨sol₀⟩ := hsol
  obtain ⟨opt, hopt⟩ := exists_optimal hε hcost sol₀
  have hCeq := optimalCost_eq hopt
  have hinit : Inv opt.1.cost (Frontier.initial P .tree).openNodes := by
    rw [Frontier.initial_tree]
    refine ⟨fun n hn => ?_, ⟨P.initial, id, 0⟩, List.mem_singleton_self _, opt.1, opt.2,
      zero_add _⟩
    rw [List.mem_singleton] at hn
    subst hn
    exact wf_root
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hpc, hrun⟩ := run_success hε hcost hw hh
      (potential (w * opt.1.cost + δ) (Frontier.initial P .tree).openNodes + 1) _ hinit
      (Nat.lt_succ_self _)
    refine ⟨⟨p, hp⟩, ?_, _, fun fuel hfuel => run_of_le_of_success _ _ hrun hfuel⟩
    rw [hCeq]
    exact_mod_cast hpc
  · intro F hF i n hi hn
    rw [hCeq]
    exact_mod_cast selected_score_le hw hh (inv_of_reach hF hinit) hi hn

/-- **Optimality of A\* tree search under an admissible heuristic.** Let $P$ be a deterministic
search problem with decidable equality of states and, at each state, a fixed finite list of its
applicable actions in a fixed order. Suppose that every step costs at least some
$\varepsilon > 0$, and that the initial state $s_0$ has a solution: a plan from $s_0$, that is, a
finite sequence of applicable actions, that ends at a goal. A plan costs the sum of its step costs.
Let $C^*$ be the optimal cost from $s_0$, the infimum of the costs of its solutions, and for each
state $s$ let $h^*(s)$ be the optimal cost from $s$, which is infinite when $s$ has no solution.
Let $h$ assign to each state $s$ a nonnegative real number $h(s) \le h^*(s)$.

Consider A\* tree search with heuristic $h$. Its frontier is a list of open nodes in insertion
order, each with a state $s$, a plan from $s_0$ to $s$ and the cost $g$ of that plan, scored by
$g + h(s)$. It starts with a frontier holding only $s_0$, with the empty plan and cost $0$. Each
step removes a node of least score, ties broken by earliest insertion, and returns its plan if its
state is a goal; otherwise it appends one child per applicable action, in the order of the actions,
whose plan extends the node's plan by that action. Then:

1. there are a solution from $s_0$ of cost $C^*$ and a natural number $N$ such that, whenever the
   search may perform at least $N$ removals, it returns that solution with its cost;
2. in every frontier obtained from the initial one by search steps, each removing a node whose
   state is not a goal and appending its children, the node that the next search step removes
   has $g + h(s) \le C^*$;
3. only finitely many plans from $s_0$ cost at most $C^*$;
4. $h(s) = 0$ for every goal state $s$.

Source: [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination
of minimum cost paths* (Lemma 1, its corollary, and Theorem 1 with its proof,
pp. 102–103)][hart1968formal], which prove that the graph search algorithm A\*, with an estimate
that never exceeds the optimal remaining cost, finds an optimal path on graphs whose arc costs are
at least a positive constant; the statement for tree search with a bound on the number of removals
is derived here. -/
theorem aStarTree_optimal [DecidableEq State] [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) (hsol : Nonempty (P.Solution P.initial))
    (h : State → ℝ≥0) (hadm : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) :
    (∃ sol : P.Solution P.initial, (sol.1.cost : ℝ≥0∞) = P.optimalCost P.initial ∧
      ∃ N : ℕ, ∀ fuel ≥ N, aStarTree P h fuel = .success sol.1 sol.1.cost) ∧
    (∀ F : Frontier P,
      Relation.ReflTransGen
        (fun F F' => Frontier.advance P (fun s _ g => g + h s) .tree F = .ok F')
        (Frontier.initial P .tree) F →
      ∀ (i : ℕ) (n : Node P), Frontier.select P (fun s _ g => g + h s) F.openNodes = some i →
        F.openNodes[i]? = some n →
          ((n.cost + h n.state : ℝ≥0) : ℝ≥0∞) ≤ P.optimalCost P.initial) ∧
    {p : P.Plan P.initial | (p.cost : ℝ≥0∞) ≤ P.optimalCost P.initial}.Finite ∧
    ∀ s, P.goal s → h s = 0 := by
  -- the general bound with `w = 1` and `δ = 0`; no solution costs less than the optimal cost
  obtain ⟨⟨sol, hle, hrun⟩, hsel⟩ := aStarTree_cost_le_mul_add P hε hcost hsol h (δ := 0) le_rfl
    fun s => by simpa using hadm s
  simp only [ENNReal.coe_one, one_mul, ENNReal.coe_zero, add_zero] at hle hsel
  have hC := hle.antisymm (Problem.optimalCost_le sol)
  refine ⟨⟨sol, hC, hrun⟩, hsel, ?_, fun s hs => ?_⟩
  · simp only [← hC, ENNReal.coe_le_coe]
    exact finite_cost_le hε hcost _ _
  · have h0 := (hadm s).trans_eq (Problem.optimalCost_eq_zero_of_goal hs)
    exact_mod_cast nonpos_iff_eq_zero.1 h0

end Cslib.Planning.DeterministicSearch

end
