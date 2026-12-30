/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch

import CSLibExt.Planning.IterativeDeepening
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tree search with a heuristic at most w times the optimal remaining cost plus δ

A search guided by a learned estimate of the remaining cost may overestimate it, by accident or
on purpose, to go faster. This module bounds how much worse the solution can be. The estimate
`h` is a cost, lower is better, and it may exceed the optimal remaining cost `h*` by a factor
`w ≥ 1` and an additive error `δ ≥ 0`: `h s ≤ w h*(s) + δ` for every state `s`, where `h*(s)`
is infinite when `s` has no solution.

The search is `aStarTree`, tree search that removes the open node of least `g + h s`, with `g`
the cost of the node's plan; states may be visited several times. The problem has decidable
equality of states, finitely many applicable actions at each state, listed in a fixed order, step
costs at least some `ε > 0`, and at least one solution from the start; the results hold when the
search may perform enough removals. Let `C*` be the optimal cost from the start.

* `aStarTree_cost_le_mul_add`: if `h s ≤ w h*(s) + δ` for every state, with `w ≥ 1` and
  `δ ≥ 0`, the search returns a solution of cost at most `w C* + δ`, and every node it removes
  has `g + h s ≤ w C* + δ`.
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

The proof follows that of `aStarTree_optimal`, with the budget `w C* + δ` in place of `C*`.

* While no goal is removed, the frontier holds a node on an optimal path, of cost `g` and with
  a remaining plan of cost `q`, so `g + q = C*`. Its score is
  `g + h s ≤ g + w q + δ ≤ w (g + q) + δ = w C* + δ`, so the removed node has score at most
  `w C* + δ`, and a removed goal has cost at most `w C* + δ`.
* Termination uses the potential: the sum, over the open nodes, of the number of plans from the
  node's state whose cost added to the node's cost is at most `w C* + δ`. These plans are
  finitely many, since every step costs at least `ε`, and expanding a node within the budget
  lowers the potential by exactly one.
* In the example, the search removes the start and then the goal reached by the direct step,
  whose score `c` is below the score `η + w (1 - η)` of the other child.

## References

* [P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths* (Lemma 1, its corollary, and Theorem 1 with its proof, pp.
  102–103)][hart1968formal] (not read; unverified)
* I. Pohl, *Heuristic search viewed as path finding in a graph*, Artificial Intelligence 1, 1970
  (not read; unverified)
* L. R. Harris, *The heuristic search under conditions of error*, Artificial Intelligence 5, 1974
  (not read; unverified)
-/

set_option autoImplicit false

open scoped NNReal ENNReal


namespace Cslib.Planning.DeterministicSearch.InflatedHeuristic

open Cslib.Planning.DeterministicSearch
open Cslib.Planning.DeterministicSearch.BestFirst

variable {State : Type*} {P : Problem State}

/-! ### Plans within a budget are finitely many -/

-- A plan with `k` steps costs at least `k ε` when every step costs at least `ε`.
private theorem length_mul_le_cost {ε : ℝ≥0} (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a)
    {s : State} (q : P.Plan s) : (q.length : ℝ≥0) * ε ≤ q.cost := by
  induction q with
  | nil s => simp [Problem.Plan.length, Problem.Plan.cost]
  | cons a tail ih =>
    simp only [Problem.Plan.length, Problem.Plan.cost, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm (P.stepCost _ a)]
    exact add_le_add ih (hcost _ a)

-- With finitely many actions at each state, the plans with at most `L` steps are finitely many.
private theorem finite_length_le [∀ s, FinEnum (P.Action s)] :
    ∀ (L : ℕ) (s : State), {q : P.Plan s | q.length ≤ L}.Finite
  | 0, s => (Set.finite_singleton (Problem.Plan.nil s)).subset fun q hq => by
    cases q with
    | nil => rfl
    | cons a tail => simp [Problem.Plan.length] at hq
  | L + 1, s => by
    refine ((Set.finite_singleton (Problem.Plan.nil s)).union (Set.finite_iUnion fun a =>
      (finite_length_le L (P.step s a)).image (Problem.Plan.cons a))).subset fun q hq => ?_
    cases q with
    | nil => exact Or.inl rfl
    | cons a tail =>
      refine Or.inr (Set.mem_iUnion.2 ⟨a, tail, ?_, rfl⟩)
      simpa [Problem.Plan.length] using hq

-- Plans within a budget are finitely many when every step costs at least `ε > 0`.
private theorem finite_cost_le [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) (s : State) (B : ℝ≥0) :
    {q : P.Plan s | q.cost ≤ B}.Finite :=
  (finite_length_le ⌊B / ε⌋₊ s).subset fun q (hq : q.cost ≤ B) => by
    change q.length ≤ ⌊B / ε⌋₊
    apply Nat.le_floor
    rw [le_div_iff₀ hε]
    exact (length_mul_le_cost hcost q).trans hq

/-! ### Nodes, children and the search step in tree mode -/

-- The node's recorded prefix extends a suffix by the node's cost and keeps the suffix's endpoint.
private abbrev WF (n : Node P) : Prop :=
  ∀ tail : P.Plan n.state,
    (n.prefixPlan tail).cost = n.cost + tail.cost ∧ (n.prefixPlan tail).endState = tail.endState

-- The children that expanding `n` appends, one per action in enumeration order.
private noncomputable def children [∀ s, FinEnum (P.Action s)] (n : Node P) : List (Node P) :=
  (FinEnum.toList (P.Action n.state)).map fun a =>
    ⟨P.step n.state a, fun tail => n.prefixPlan (.cons a tail), n.cost + P.stepCost n.state a⟩

-- The root satisfies the invariant of nodes.
private theorem wf_root : WF (⟨P.initial, id, 0⟩ : Node P) :=
  fun tail => ⟨by simp, rfl⟩

-- The children of a node satisfying the invariant of nodes satisfy it.
private theorem wf_of_mem_children [∀ s, FinEnum (P.Action s)] {n c : Node P} (hn : WF n)
    (hc : c ∈ children n) : WF c := by
  simp only [children, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  intro tail
  obtain ⟨h1, h2⟩ := hn (.cons a tail)
  refine ⟨?_, h2⟩
  rw [h1]
  simp only [Problem.Plan.cost, add_assoc]

-- In tree mode, admitting children appends them to the open nodes.
private theorem foldl_enqueue_tree_openNodes [DecidableEq State] (l : List (Node P))
    (F : Frontier P) : (l.foldl (Frontier.enqueue P .tree) F).openNodes = F.openNodes ++ l := by
  induction l generalizing F with
  | nil => simp
  | cons c l ih =>
    obtain ⟨nodes, reached⟩ := F
    rw [List.foldl_cons, ih, Frontier.enqueue_tree]
    simp

-- In tree mode, expanding a node appends its children to the open nodes.
private theorem expand_tree_openNodes [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (F : Frontier P) (n : Node P) :
    (Frontier.expand P .tree F n).openNodes = F.openNodes ++ children n := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨s, b, g⟩ := n
  rw [Frontier.expand_eq, foldl_enqueue_tree_openNodes]
  rfl

-- Selection fails exactly on an empty list of open nodes.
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

-- Every open node satisfies the invariant of nodes, and one lies on a path of cost `C` to a goal.
private abbrev Inv (C : ℝ≥0) (nodes : List (Node P)) : Prop :=
  (∀ n ∈ nodes, WF n) ∧ ∃ n ∈ nodes, OnPath C n

-- On a path of cost `C` to a goal, the score is at most `w C + δ`.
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

-- The node selected from a frontier satisfying the invariant has score at most `w C + δ`.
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

-- Removing a node that is not a goal and appending its children keeps the invariant.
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

-- A step on an empty list of open nodes fails.
private theorem advance_of_nil {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (reached : List (State × ℝ≥0 × Bool)) :
    Frontier.advance P score .tree ⟨[], reached⟩ = .error .failure := by
  rw [Frontier.advance_eq]
  rfl

-- A step that selects a goal returns its plan and cost.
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

-- A step that selects a node that is not a goal removes it and expands it.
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

-- Plans from the node's state whose cost added to the node's cost is at most `B`.
private noncomputable def count (B : ℝ≥0) (n : Node P) : ℕ :=
  Nat.card {q : P.Plan n.state // n.cost + q.cost ≤ B}

-- The sum of the counts over the open nodes.
private noncomputable def potential (B : ℝ≥0) (nodes : List (Node P)) : ℕ :=
  (nodes.map (count B)).sum

-- Plans from `s` within budget: the empty plan, or a first action followed by a plan within the
-- remaining budget.
private def planEquiv (s : State) (g B : ℝ≥0) (hg : g ≤ B) :
    {q : P.Plan s // g + q.cost ≤ B} ≃
      Option (Σ a : P.Action s, {q : P.Plan (P.step s a) // g + P.stepCost s a + q.cost ≤ B})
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

-- The count of a node within budget is one plus the counts of its children.
private theorem count_eq [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) {B : ℝ≥0} {n : Node P}
    (hn : n.cost ≤ B) : count B n = 1 + ((children n).map (count B)).sum := by
  classical
  have hfin : ∀ (s : State) (g : ℝ≥0), Finite {q : P.Plan s // g + q.cost ≤ B} := fun s g =>
    have hS : {q : P.Plan s | g + q.cost ≤ B}.Finite :=
      (finite_cost_le hε hcost s B).subset fun q (hq : g + q.cost ≤ B) =>
        show q.cost ≤ B from le_trans le_add_self hq
    hS.to_subtype
  have hsum : ((children n).map (count B)).sum =
      ∑ a, Nat.card
        {q : P.Plan (P.step n.state a) // n.cost + P.stepCost n.state a + q.cost ≤ B} := by
    simp only [children, List.map_map]
    rw [← List.sum_toFinset _ FinEnum.nodup_toList]
    refine Finset.sum_congr ?_ fun a _ => rfl
    ext a
    simp [FinEnum.mem_toList]
  rw [count, Nat.card_congr (planEquiv n.state n.cost B hn), Finite.card_option, Nat.card_sigma,
    hsum]
  exact Nat.add_comm _ _

-- Expanding a node within budget lowers the potential by one.
private theorem potential_step [∀ s, FinEnum (P.Action s)] {ε : ℝ≥0} (hε : 0 < ε)
    (hcost : ∀ s (a : P.Action s), ε ≤ P.stepCost s a) {B : ℝ≥0} {nodes : List (Node P)}
    {i : ℕ} {m : Node P} (hm : nodes[i]? = some m) (hmB : m.cost ≤ B) :
    potential B (nodes.eraseIdx i ++ children m) + 1 = potential B nodes := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  have h₁ := List.CommMonoid.add_sum_eraseIdx (l := nodes.map (count B)) (i := i)
    (by simpa using hlt)
  have h₂ := count_eq hε hcost hmB
  rw [List.eraseIdx_map, List.getElem_map] at h₁
  simp only [potential, List.map_append, List.sum_append]
  omega

/-! ### Termination and the reached frontiers -/

section Run

variable [DecidableEq State] [∀ s, FinEnum (P.Action s)]

-- A search that succeeds keeps the same result with more fuel.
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

-- A search that succeeds keeps the same result with any larger fuel.
private theorem run_of_le_of_success {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) {p : P.Plan P.initial}
    {c : ℝ≥0} {N : ℕ} {F : Frontier P} (h : run P score mode N F = .success p c) {fuel : ℕ}
    (hfuel : N ≤ fuel) : run P score mode fuel F = .success p c := by
  induction fuel, hfuel using Nat.le_induction with
  | base => exact h
  | succ fuel _ ih => exact run_succ_of_success score mode fuel F ih

-- With the potential below the fuel, the search succeeds with a goal of cost at most `w C + δ`.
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

end Cslib.Planning.DeterministicSearch.InflatedHeuristic

@[expose] public section

namespace Cslib.Planning.DeterministicSearch

open BestFirst InflatedHeuristic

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
  -- an optimal solution, from the optimality of the search with the zero heuristic
  obtain ⟨opt, hopt, -⟩ := (aStarTree_optimal P hε hcost hsol (fun _ => 0) fun s => by simp).1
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
    rw [← hopt]
    exact_mod_cast hpc
  · intro F hF i n hi hn
    rw [← hopt]
    exact_mod_cast selected_score_le hw hh (inv_of_reach hF hinit) hi hn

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
    -- the first step expands the root
    have hroot : Frontier.select P score [⟨P.initial, id, 0⟩] = some 0 := rfl
    have h1 := advance_of_not_goal score [] hroot rfl (by change ¬((0 : Fin 3) = 2); decide)
    -- the frontier after it holds the children of the root, the goal first
    set child0 : Node P := ⟨2, fun tail => .cons (0 : Fin 2) tail, 0 + c⟩
    set child1 : Node P := ⟨1, fun tail => .cons (1 : Fin 2) tail, 0 + η⟩
    have hF1 : (Frontier.expand P .tree ⟨[⟨P.initial, id, 0⟩].eraseIdx 0, []⟩
        ⟨P.initial, id, 0⟩) = ⟨[child0, child1], []⟩ := rfl
    -- the second step selects the goal, whose score `c` is below `η + w (1 - η)`
    have hsc0 : score child0.state (child0.prefixPlan (.nil child0.state)) child0.cost = c := by
      change 0 + c + w * trapHeuristic η 2 = c
      simp [trapHeuristic]
    have hsc1 : score child1.state (child1.prefixPlan (.nil child1.state)) child1.cost =
        η + w * (1 - η) := by
      change 0 + η + w * trapHeuristic η 1 = η + w * (1 - η)
      simp [trapHeuristic]
    have hsel : Frontier.select P score [child0, child1] = some 0 := by
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1
        (mt (select_eq_none_iff score [child0, child1]).1 (List.cons_ne_nil _ _))
      obtain ⟨n, hn, hmin⟩ := select_spec score hi
      rw [hi]
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hn
      change i < 2 at hlt
      by_contra hne
      have hi1 : i = 1 := by
        have : i ≠ 0 := fun h => hne (by rw [h])
        omega
      subst hi1
      have hn1 : n = child1 := (Option.some.inj hn).symm
      subst hn1
      have := hmin child0 List.mem_cons_self
      rw [hsc0, hsc1] at this
      exact absurd hcw (not_lt.2 this)
    have h2 := advance_of_goal score [] hsel rfl (by change (2 : Fin 3) = 2; rfl)
    change run P score .tree (k + 2) (Frontier.initial P .tree) = _
    rw [run_succ, Frontier.initial_tree, h1]
    dsimp only
    rw [hF1, run_succ, h2]
    change Outcome.success _ (0 + c) = _
    rw [zero_add]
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
