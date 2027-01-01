/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.BestFirstSearch
public import Mathlib.Data.FinEnum
import Mathlib.Tactic.NormNum

/-!
# Reopening in A\* graph search on a family, ties by insertion: $2^m + 1$ against $m + 2$ removals

Does A\* graph search need to reopen the states it has already removed? For every $m \ge 1$ we give
a search problem on the states $0, 1, \dots, m + 1$ whose action costs are natural numbers at least
$1$, with a heuristic that is admissible and, for $m \ge 2$, not consistent. On it, A\* graph search
with reopening and ties broken by earliest insertion removes exactly $2^m + 1$ nodes and returns a
plan of least cost, $2^{m+1} + 2m + 1$. Without reopening, with the same tie rule, it removes
exactly $m + 2$ nodes and returns a plan of cost $2^{m+2} + 2m - 3$. With the heuristic $0$, with or
without reopening and with the same tie rule, the search removes exactly $m + 2$ nodes and returns a
plan of least cost. For $m = 10$: $1025$ removals and cost $2069$ with reopening, $12$ removals and
cost $4113$ without.

**Setting.** The start is the state $m + 1$ and the goal is the state $0$. At a state $k$ an action
is a state $j$: for $1 \le j < k$ it moves to $j$ at cost $2^k - 2^{j+1} + (k - j)$; for $k = 1$ and
$j = 0$ it moves to the goal at cost $2^{m+1} + m + 1$; every other action stays at $k$ at cost $1$.
The heuristic is $2^{k+1} + 2k - 4$ at a state $1 \le k \le m$ and $0$ at the start and at the goal.
No subtraction in these formulas goes below $0$: for $j < k$ one has $2^{j+1} \le 2^k$, with
equality for $j = k - 1$. The searches are best-first graph searches in discrete steps. At each step
a search removes an open node of least score, the earliest inserted among those; it returns the
node's plan if its state is the goal, and otherwise generates one child per action, in increasing
order of the actions. The score of a node with cost $g$ so far at state $k$ is $g + h(k)$; with the
heuristic above this is A\* graph search. The search keeps, for every state reached, the least cost
found so far. A child whose cost is not below the entry of its state is dropped; any other child
lowers that entry and replaces the open node of its state, if any. With reopening the child is open,
also when its state has been removed before; without reopening a child of a state removed before is
not open, and only the entry of the state is lowered. A search removes exactly $R$ nodes when it
reports that it has spent its allowance with a nonempty frontier for every allowance of fewer than
$R$ removals, and returns one and the same plan, with its cost, for every allowance of at least $R$
removals.

* `reopenFamily`, `instFinEnumAction`: the family as a deterministic search problem, its actions
  listed in increasing order.
* `reopenHeuristic`: the heuristic $2^{k+1} + 2k - 4$ at $1 \le k \le m$, and $0$ at the start and
  at the goal.
* `reopenFamily_facts`: for every $m$, every action of the family costs at least $1$, the heuristic
  is admissible, for $m \ge 2$ it is not consistent, and the least cost from the start to the goal
  is $2^{m+1} + 2m + 1$.
* `bestFirst_reopen`: for every $m \ge 1$, A\* graph search on the family with reopening, the
  heuristic above and ties broken by earliest insertion removes exactly $2^m + 1$ nodes and returns
  a plan of least cost.
* `bestFirst_noReopen`: for every $m \ge 1$, A\* graph search on the family without reopening, with
  the heuristic above and ties broken by earliest insertion, removes exactly $m + 2$ nodes and
  returns a plan of cost $2^{m+2} + 2m - 3$.
* `bestFirst_zeroHeuristic`: for every $m \ge 1$, best-first graph search on the family with the
  score $g$ (the heuristic $0$), with or without reopening and with ties broken by earliest
  insertion, removes exactly $m + 2$ nodes and returns a plan of least cost.

**Reading.** For $m = 1, \dots, 5$, A\* graph search with reopening removes $3, 5, 9, 17, 33$
nodes and returns plans of costs $7, 13, 23, 41, 75$; without reopening it removes $3, 4, 5, 6, 7$
nodes and returns plans of costs $7, 17, 35, 69, 135$.

## References

* P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics 4 (1968).
* A. Martelli, *On the complexity of admissible search algorithms*, Artificial Intelligence 8
  (1977).
* J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem Solving*,
  Addison-Wesley, 1984.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Cslib.Planning.AStarReopening

open Cslib.Planning.DeterministicSearch

/-- **The family: moves from a state $k$ down to every state $1 \le j < k$, a move from $1$ to the
goal $0$, and every other action a self-loop of cost $1$.** For a natural number $m$, the
deterministic search problem whose states are $0, 1, \dots, m + 1$, whose start is $m + 1$ and whose
goal is $0$. At a state $k$ an action is a state $j$, and:

* for $1 \le j < k$, the action moves to $j$ at cost $2^k - 2^{j+1} + (k - j)$, where no subtraction
  goes below $0$ since $j < k$ gives $2^{j+1} \le 2^k$;
* for $k = 1$ and $j = 0$, it moves to the goal at cost $2^{m+1} + m + 1$;
* every other action stays at $k$ at cost $1$.

Source: introduced here, as notation. -/
abbrev reopenFamily (m : ℕ) : Problem (Fin (m + 2)) where
  initial := Fin.last (m + 1)
  Action _ := Fin (m + 2)
  step k a := if (1 ≤ a.1 ∧ a.1 < k.1) ∨ (k.1 = 1 ∧ a.1 = 0) then a else k
  goal s := s = 0
  goalDecidable := inferInstance
  stepCost k a :=
    if 1 ≤ a.1 ∧ a.1 < k.1 then ((2 ^ k.1 - 2 ^ (a.1 + 1) + (k.1 - a.1) : ℕ) : ℝ≥0)
    else if k.1 = 1 ∧ a.1 = 0 then ((2 ^ (m + 1) + m + 1 : ℕ) : ℝ≥0) else 1

/-- **The actions of the family, listed in increasing order.** For natural numbers $m$ and a state
$s$ of the family, the listing $0, 1, \dots, m + 1$ of the actions at $s$.

Source: introduced here, as notation. -/
instance instFinEnumAction (m : ℕ) (s : Fin (m + 2)) : FinEnum ((reopenFamily m).Action s) :=
  inferInstanceAs (FinEnum (Fin (m + 2)))

/-- **The heuristic of the family: $2^{k+1} + 2k - 4$ at a state $1 \le k \le m$, and $0$ at the
start and at the goal.** For a natural number $m$ and a state $k$ of the family, the value
$2^{k+1} + 2k - 4$ when $1 \le k \le m$, where $2^{k+1} + 2k \ge 6$ so that the subtraction is of a
smaller number, and $0$ when $k = 0$ or $k = m + 1$.

Source: introduced here, as notation. -/
def reopenHeuristic (m : ℕ) (k : Fin (m + 2)) : ℝ≥0 :=
  if 1 ≤ k.1 ∧ k.1 ≤ m then ((2 ^ (k.1 + 1) + 2 * k.1 - 4 : ℕ) : ℝ≥0) else 0

/-! ### Graph-mode best-first search through abstract frontiers -/

section Graph

open Cslib.Planning.DeterministicSearch.BestFirst

variable {State : Type*} {P : Problem State} [DecidableEq State]

-- The node's recorded prefix extends a suffix by the node's cost and keeps the suffix's endpoint.
private def WF (n : Node P) : Prop :=
  ∀ tail : P.Plan n.state,
    (n.prefixPlan tail).cost = n.cost + tail.cost ∧ (n.prefixPlan tail).endState = tail.endState

omit [DecidableEq State] in
-- The root has the recorded prefix property.
private theorem wf_root : WF (⟨P.initial, id, 0⟩ : Node P) :=
  fun _ => ⟨by simp, rfl⟩

-- A frontier described by the open cost and the table entry of every state.
private def Rep (F : Frontier P) (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) :
    Prop :=
  F.openNodes.Pairwise (fun a b => a.state ≠ b.state) ∧
  (∀ n ∈ F.openNodes, o n.state = some n.cost ∧ WF n) ∧
  (∀ u g, o u = some g → ∃ n ∈ F.openNodes, n.state = u) ∧
  (∀ u, F.reached.find? (fun e => decide (e.1 = u)) = (r u).map fun p => (u, p.1, p.2)) ∧
  (∀ u g, o u = some g → r u = some (g, false))

-- Whether an arrival at `j` with cost `g` is strictly better than the table entry of `j`.
private noncomputable def better (r : State → Option (ℝ≥0 × Bool)) (j : State) (g : ℝ≥0) : Bool :=
  (r j).all fun p => decide (g < p.1)

-- Whether an improved arrival at `j` stays closed.
private def shut (allow : Bool) (r : State → Option (ℝ≥0 × Bool)) (j : State) : Bool :=
  !allow && (r j).any fun p => p.2

-- The open costs after adding an arrival at `j` with cost `g`.
private noncomputable def enqO (allow : Bool) (o : State → Option ℝ≥0)
    (r : State → Option (ℝ≥0 × Bool)) (j : State) (g : ℝ≥0) : State → Option ℝ≥0 :=
  fun u => if u = j ∧ better r j g = true ∧ shut allow r j = false then some g else o u

-- The table after adding an arrival at `j` with cost `g`.
private noncomputable def enqR (allow : Bool) (r : State → Option (ℝ≥0 × Bool)) (j : State)
    (g : ℝ≥0) : State → Option (ℝ≥0 × Bool) :=
  fun u => if u = j ∧ better r j g = true then some (g, shut allow r j) else r u

-- The test of the search against the abstract improvement test.
private theorem any_le_eq (x : Option (ℝ≥0 × Bool)) (g : ℝ≥0) :
    (x.any fun p => decide (p.1 ≤ g)) = !(x.all fun p => decide (g < p.1)) := by
  cases x with
  | none => rfl
  | some p =>
    simp only [Option.any_some, Option.all_some]
    by_cases h : p.1 ≤ g
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]

-- Adding a child in graph mode, described on the abstract frontier.
private theorem rep_enqueue (allow : Bool) {nodes : List (Node P)}
    {reached : List (State × ℝ≥0 × Bool)} {o : State → Option ℝ≥0}
    {r : State → Option (ℝ≥0 × Bool)} (hF : Rep ⟨nodes, reached⟩ o r) {n : Node P} (hn : WF n) :
    Rep (Frontier.enqueue P (.graph allow) ⟨nodes, reached⟩ n) (enqO allow o r n.state n.cost)
      (enqR allow r n.state n.cost) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  obtain ⟨s, b, g⟩ := n
  have hwf := hn
  rw [Frontier.enqueue_graph]
  simp only [h4 s, Option.any_map, any_le_eq]
  by_cases hb : better r s g = true
  · have hb' : ((r s).all fun p => decide (g < p.1)) = true := hb
    simp only [hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hsh : (!allow && (r s).any fun p => p.2) = shut allow r s := rfl
    rw [hsh]
    -- the table
    have hfind : ∀ u, List.find? (fun e => decide (e.1 = u))
        ((s, g, shut allow r s) :: reached.filter (fun e => decide (e.1 ≠ s))) =
          (enqR allow r s g u).map fun p => (u, p.1, p.2) := by
      intro u
      by_cases hu : u = s
      · subst hu
        simp [enqR, hb]
      · rw [List.find?_cons_of_neg (by simp [Ne.symm hu]), List.find?_filter]
        simp only [enqR, hu, false_and, ↓reduceIte]
        rw [← h4 u]
        congr 1
        funext e
        by_cases he : e.1 = u
        · simp [he, hu]
        · simp [he]
    by_cases hc : shut allow r s = true
    · -- the state stays closed: the open list is unchanged
      simp only [hc, ↓reduceIte]
      rw [hc] at hfind
      have hoS : o s = none := by
        cases hos : o s with
        | none => rfl
        | some c =>
          have := h5 s c hos
          simp [shut, this] at hc
      have hO : enqO allow o r s g = o := by
        funext u
        simp [enqO, hc]
      rw [hO]
      refine ⟨h1, h2, h3, hfind, fun u c hu => ?_⟩
      have hus : u ≠ s := fun h => by
        rw [h, hoS] at hu
        exact Option.some_ne_none c hu.symm
      simp only [enqR, hus, false_and, ↓reduceIte]
      exact h5 u c hu
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hc] at hfind
      refine ⟨?_, ?_, ?_, hfind, ?_⟩
      · -- states stay distinct
        rw [List.pairwise_append]
        refine ⟨?_, by simp, ?_⟩
        · exact h1.filter _
        · intro a ha c hc'
          simp only [List.mem_singleton] at hc'
          subst hc'
          obtain ⟨-, ha2⟩ := List.mem_filter.1 ha
          obtain ⟨t, _, _⟩ := a
          simpa using ha2
      · intro n hn
        rcases List.mem_append.1 hn with hn | hn
        · obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
          obtain ⟨t, b', g'⟩ := n
          have hts : t ≠ s := by simpa using hn2
          obtain ⟨ho, hw⟩ := h2 _ hn1
          refine ⟨?_, hw⟩
          simp only [enqO, hts, false_and, ↓reduceIte]
          exact ho
        · simp only [List.mem_singleton] at hn
          subst hn
          refine ⟨?_, hwf⟩
          change (if s = s ∧ better r s g = true ∧ shut allow r s = false then some g else o s) =
            some g
          rw [ite_eq_left ⟨rfl, hb, hc⟩]
      · intro u c hu
        by_cases hus : u = s
        · subst hus
          exact ⟨⟨u, b, g⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · simp only [enqO, hus, false_and, ↓reduceIte] at hu
          obtain ⟨n, hn, hns⟩ := h3 u c hu
          refine ⟨n, List.mem_append_left _ (List.mem_filter.2 ⟨hn, ?_⟩), hns⟩
          obtain ⟨t, _, _⟩ := n
          simp only at hns
          subst hns
          simpa using hus
      · intro u c hu
        by_cases hus : u = s
        · subst hus
          simp only [enqO, enqR, hb, hc, and_self, ↓reduceIte, Option.some.injEq] at hu ⊢
          rw [hu]
        · simp only [enqO, hus, false_and, ↓reduceIte] at hu
          simp only [enqR, hus, false_and, ↓reduceIte]
          exact h5 u c hu
  · simp only [Bool.not_eq_true] at hb
    have hb' : ((r s).all fun p => decide (g < p.1)) = false := hb
    simp only [hb', Bool.not_false, ↓reduceIte]
    have hO : enqO allow o r s g = o := by
      funext u
      simp [enqO, hb]
    have hR : enqR allow r s g = r := by
      funext u
      simp [enqR, hb]
    rw [hO, hR]
    exact ⟨h1, h2, h3, h4, h5⟩

-- Adding a list of children, described on the abstract frontier.
private theorem rep_foldl (allow : Bool) (L : List (Node P)) (hL : ∀ n ∈ L, WF n) :
    ∀ (F : Frontier P) (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)), Rep F o r →
      Rep (L.foldl (Frontier.enqueue P (.graph allow)) F)
        (L.foldl (fun X n => (enqO allow X.1 X.2 n.state n.cost, enqR allow X.2 n.state n.cost))
          (o, r)).1
        (L.foldl (fun X n => (enqO allow X.1 X.2 n.state n.cost, enqR allow X.2 n.state n.cost))
          (o, r)).2 := by
  induction L with
  | nil => intro F o r hF; exact hF
  | cons n L ih =>
    intro F o r hF
    obtain ⟨nodes, reached⟩ := F
    simp only [List.foldl_cons]
    exact ih (fun n' hn' => hL n' (List.mem_cons_of_mem _ hn')) _ _ _
      (rep_enqueue allow hF (hL n (List.mem_cons_self)))

-- Removing the selected node and closing its state, described on the abstract frontier.
private theorem rep_erase {nodes : List (Node P)} {reached : List (State × ℝ≥0 × Bool)}
    {o : State → Option ℝ≥0} {r : State → Option (ℝ≥0 × Bool)}
    (hF : Rep ⟨nodes, reached⟩ o r) {idx : ℕ} {n : Node P} (hn : nodes[idx]? = some n) :
    Rep ⟨nodes.eraseIdx idx,
        reached.map fun e => if e.1 = n.state then (e.1, e.2.1, true) else e⟩
      (Function.update o n.state none) (Function.update r n.state (some (n.cost, true))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hmem : n ∈ nodes := List.mem_of_getElem? hn
  have hon := (h2 n hmem).1
  have hrn := h5 _ _ hon
  obtain ⟨hidx, hni⟩ := List.getElem?_eq_some_iff.1 hn
  -- every other open node has another state
  have hne : ∀ n' ∈ nodes.eraseIdx idx, n'.state ≠ n.state := by
    intro n' hn'
    obtain ⟨j, hj, hji, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hn'
    rw [← hni]
    rcases Nat.lt_or_gt_of_ne hji with hlt | hlt
    · exact List.pairwise_iff_getElem.1 h1 j idx hj hidx hlt
    · exact (List.pairwise_iff_getElem.1 h1 idx j hidx hj hlt).symm
  refine ⟨h1.sublist (List.eraseIdx_sublist _ _), fun n' hn' => ?_, fun u c hu => ?_,
    fun u => ?_, fun u c hu => ?_⟩
  · have := h2 n' (List.mem_of_mem_eraseIdx hn')
    rw [Function.update_of_ne (hne n' hn')]
    exact this
  · by_cases hus : u = n.state
    · subst hus
      rw [Function.update_self] at hu
      exact (Option.some_ne_none c hu.symm).elim
    · rw [Function.update_of_ne hus] at hu
      obtain ⟨n', hn', rfl⟩ := h3 u c hu
      refine ⟨n', ?_, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hn'
      refine List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun hji => hus ?_, rfl⟩
      subst hji
      rw [hni]
  · rw [List.find?_map]
    have hp : ((fun e : State × ℝ≥0 × Bool => decide (e.1 = u)) ∘
        fun e => if e.1 = n.state then (e.1, e.2.1, true) else e) =
          fun e => decide (e.1 = u) := by
      funext e
      by_cases he : e.1 = n.state <;> simp [he]
    rw [hp, h4 u]
    by_cases hus : u = n.state
    · subst hus
      simp [hrn]
    · rw [Function.update_of_ne hus]
      cases hru : r u with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.some.injEq]
        exact ite_eq_right hus
  · by_cases hus : u = n.state
    · subst hus
      rw [Function.update_self] at hu
      exact (Option.some_ne_none c hu.symm).elim
    · rw [Function.update_of_ne hus] at hu ⊢
      exact h5 u c hu

omit [DecidableEq State] in
-- The selection fails exactly on an empty list of open nodes.
private theorem select_eq_none_iff (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0)
    (nodes : List (Node P)) : Frontier.select P score nodes = none ↔ nodes = [] := by
  rw [Frontier.select_eq, Option.map_eq_none_iff, List.min?_eq_none_iff, List.map_eq_nil_iff,
    List.zipIdx_eq_nil_iff]

omit [DecidableEq State] in
-- The selected index holds a node of least score.
private theorem select_spec (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0)
    {nodes : List (Node P)} {idx : ℕ} (hi : Frontier.select P score nodes = some idx) :
    ∃ n, nodes[idx]? = some n ∧ ∀ m ∈ nodes,
      score n.state (n.prefixPlan (.nil n.state)) n.cost ≤
        score m.state (m.prefixPlan (.nil m.state)) m.cost := by
  rw [Frontier.select_eq, Option.map_eq_some_iff] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  have hle : ∀ x ∈ (nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, idx) =>
      (toLex (score s (buildPlan (.nil s)) g, idx) : ℝ≥0 ×ₗ ℕ)), k ≤ x :=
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

-- With a score `g + h s` and a unique open state of least score, the search selects its node.
private theorem select_unique (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0) (h : State → ℝ≥0)
    (hsc : ∀ s p g, score s p g = g + h s) {nodes : List (Node P)}
    {reached : List (State × ℝ≥0 × Bool)} {o : State → Option ℝ≥0}
    {r : State → Option (ℝ≥0 × Bool)} (hF : Rep ⟨nodes, reached⟩ o r) {k : State} {g : ℝ≥0}
    (hk : o k = some g) (hmin : ∀ u c, o u = some c → u ≠ k → g + h k < c + h u) :
    ∃ idx n, Frontier.select P score nodes = some idx ∧ nodes[idx]? = some n ∧ n.state = k ∧
      n.cost = g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  obtain ⟨nk, hnk, hnks⟩ := h3 k g hk
  obtain ⟨idx, hidx⟩ := Option.ne_none_iff_exists'.1
    (mt (select_eq_none_iff score nodes).1 (List.ne_nil_of_mem hnk))
  obtain ⟨n, hn, hmin'⟩ := select_spec score hidx
  have hnmem : n ∈ nodes := List.mem_of_getElem? hn
  have hon := (h2 n hnmem).1
  have hokn := (h2 nk hnk).1
  rw [hnks, hk, Option.some.injEq] at hokn
  have hle := hmin' nk hnk
  rw [hsc, hsc, ← hokn, hnks] at hle
  by_cases hns : n.state = k
  · refine ⟨idx, n, hidx, hn, hns, ?_⟩
    rw [hns, hk, Option.some.injEq] at hon
    exact hon.symm
  · exact absurd hle (not_le.2 (hmin n.state n.cost hon hns))

-- A step that selects a goal node returns its plan and cost.
private theorem advance_of_goal [∀ s, FinEnum (P.Action s)] (mode : Mode)
    (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {idx : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some idx) (hm : nodes[idx]? = some m)
    (hgoal : P.goal m.state) :
    Frontier.advance P score mode ⟨nodes, reached⟩ =
      .error (.success (m.prefixPlan (.nil m.state)) m.cost) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_left hgoal

-- A step that selects a node off the goal removes and expands it.
private theorem advance_of_not_goal [∀ s, FinEnum (P.Action s)] (mode : Mode)
    (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {idx : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some idx) (hm : nodes[idx]? = some m)
    (hgoal : ¬ P.goal m.state) :
    Frontier.advance P score mode ⟨nodes, reached⟩ =
      .ok (Frontier.expand P mode ⟨nodes.eraseIdx idx, reached⟩ m) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_right hgoal

-- The abstract frontier after expanding the state `k` reached at cost `g`.
private noncomputable def absExpand [∀ s, FinEnum (P.Action s)] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (k : State) (g : ℝ≥0) :
    (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool)) :=
  (FinEnum.toList (P.Action k)).foldl
    (fun X a => (enqO allow X.1 X.2 (P.step k a) (g + P.stepCost k a),
      enqR allow X.2 (P.step k a) (g + P.stepCost k a)))
    (Function.update o k none, Function.update r k (some (g, true)))

-- One step of graph-mode search from a frontier with a unique open state of least score.
private theorem rep_advance [∀ s, FinEnum (P.Action s)] (allow : Bool)
    (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0) (h : State → ℝ≥0)
    (hsc : ∀ s p g, score s p g = g + h s) {F : Frontier P} {o : State → Option ℝ≥0}
    {r : State → Option (ℝ≥0 × Bool)} (hF : Rep F o r) {k : State} {g : ℝ≥0}
    (hk : o k = some g) (hmin : ∀ u c, o u = some c → u ≠ k → g + h k < c + h u) :
    (¬ P.goal k → ∃ F', Frontier.advance P score (.graph allow) F = .ok F' ∧
      Rep F' (absExpand (P := P) allow o r k g).1 (absExpand (P := P) allow o r k g).2) ∧
    (P.goal k → ∃ p : P.Plan P.initial, p.endState = k ∧ p.cost = g ∧
      Frontier.advance P score (.graph allow) F = .error (.success p g)) := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨idx, n, hidx, hn, hns, hnc⟩ := select_unique score h hsc hF hk hmin
  have hwf : WF n := (hF.2.1 n (List.mem_of_getElem? hn)).2
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · refine ⟨_, advance_of_not_goal _ score reached hidx hn (hns ▸ hg), ?_⟩
    have he := rep_erase hF hn
    obtain ⟨s, b, c⟩ := n
    simp only at hns hnc
    subst hns hnc
    rw [Frontier.expand_eq]
    have hL : ∀ x ∈ (FinEnum.toList (P.Action s)).map (fun a =>
        (⟨P.step s a, (fun tail => b (.cons a tail)), c + P.stepCost s a⟩ : Node P)), WF x := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      intro tail
      obtain ⟨h1, h2⟩ := hwf (.cons a tail)
      refine ⟨?_, h2⟩
      rw [h1]
      simp only [Problem.Plan.cost, add_assoc]
    have := rep_foldl allow _ hL _ _ _ he
    have e1 : absExpand (P := P) allow o r s c =
        ((FinEnum.toList (P.Action s)).map (fun a =>
          (⟨P.step s a, (fun tail => b (.cons a tail)), c + P.stepCost s a⟩ : Node P))).foldl
          (fun X n => (enqO allow X.1 X.2 n.state n.cost, enqR allow X.2 n.state n.cost))
          (Function.update o s none, Function.update r s (some (c, true))) := by
      rw [List.foldl_map]
      rfl
    rw [e1]
    exact this
  · refine ⟨n.prefixPlan (.nil n.state), ?_, ?_, ?_⟩
    · rw [(hwf (.nil n.state)).2, ← hns]
      rfl
    · rw [(hwf (.nil n.state)).1, ← hnc]
      simp [Problem.Plan.cost]
    · rw [advance_of_goal _ score reached hidx hn (hns ▸ hg), hnc]

variable [∀ s, FinEnum (P.Action s)]

-- `n` steps of the abstract search, each removing the unique open state of least score `g + h`.
private inductive Reach (allow : Bool) (h : State → ℝ≥0) :
    ℕ → (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool)) →
      (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool)) → Prop
  | refl (X : (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool))) : Reach allow h 0 X X
  | step {n : ℕ} {X Y : (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool))} (k : State)
      (g : ℝ≥0) (hk : X.1 k = some g) (hg : ¬ P.goal k)
      (hmin : ∀ u c, X.1 u = some c → u ≠ k → g + h k < c + h u)
      (hY : Reach allow h n (absExpand (P := P) allow X.1 X.2 k g) Y) : Reach allow h (n + 1) X Y

-- Abstract runs compose.
private theorem Reach.trans {allow : Bool} {h : State → ℝ≥0} {a b : ℕ}
    {X Y Z : (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool))}
    (hXY : Reach (P := P) allow h a X Y) (hYZ : Reach (P := P) allow h b Y Z) :
    Reach (P := P) allow h (a + b) X Z := by
  induction hXY with
  | refl X => simpa using hYZ
  | @step n X Y k g hk hg hmin hY ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega]
    exact Reach.step k g hk hg hmin (ih hYZ)

-- An abstract run is followed by the search on every frontier that it describes.
private theorem run_of_reach (allow : Bool) (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0)
    (h : State → ℝ≥0) (hsc : ∀ s p g, score s p g = g + h s) {n : ℕ}
    {X Y : (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool))}
    (hR : Reach (P := P) allow h n X Y) :
    ∀ F : Frontier P, Rep F X.1 X.2 → ∃ F', Rep F' Y.1 Y.2 ∧
      (∀ fuel, BestFirst.run P score (.graph allow) (n + fuel) F =
        BestFirst.run P score (.graph allow) fuel F') ∧
      ∀ fuel < n, BestFirst.run P score (.graph allow) fuel F = .exhausted := by
  induction hR with
  | refl X =>
    intro F hF
    exact ⟨F, hF, fun fuel => by rw [zero_add], fun fuel h0 => absurd h0 (Nat.not_lt_zero _)⟩
  | @step n X Y k g hk hg hmin hY ih =>
    intro F hF
    obtain ⟨F₁, hF₁, hrep⟩ := (rep_advance allow score h hsc hF hk hmin).1 hg
    obtain ⟨F', hF', hrun, hex⟩ := ih F₁ hrep
    refine ⟨F', hF', fun fuel => ?_, fun fuel hfuel => ?_⟩
    · rw [show n + 1 + fuel = (n + fuel) + 1 by omega, BestFirst.run_succ, hF₁]
      exact hrun fuel
    · rcases fuel with _ | f
      · obtain ⟨nodes, reached⟩ := F
        obtain ⟨n, hn, -⟩ := hF.2.2.1 k g hk
        rw [BestFirst.run_zero]
        have : nodes.isEmpty = false := List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hn)
        simp [this]
      · rw [BestFirst.run_succ, hF₁]
        exact hex f (by omega)

omit [∀ s, FinEnum (P.Action s)] in
-- The initial frontier of graph-mode search, described abstractly.
private theorem rep_initial (allow : Bool) :
    Rep (Frontier.initial P (.graph allow)) (Function.update (fun _ => none) P.initial (some 0))
      (Function.update (fun _ => none) P.initial (some (0, false))) := by
  rw [Frontier.initial_graph]
  refine ⟨List.pairwise_singleton _ _, fun n hn => ?_, fun u c hu => ?_, fun u => ?_,
    fun u c hu => ?_⟩
  · simp only [List.mem_singleton] at hn
    subst hn
    exact ⟨Function.update_self _ _ _, wf_root⟩
  · by_cases hu' : u = P.initial
    · subst hu'
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · rw [Function.update_of_ne hu'] at hu
      exact (Option.some_ne_none c hu.symm).elim
  · by_cases hu' : u = P.initial
    · subst hu'
      simp
    · rw [Function.update_of_ne hu']
      simp [Ne.symm hu']
  · by_cases hu' : u = P.initial
    · subst hu'
      rw [Function.update_self] at hu ⊢
      rw [← Option.some.inj hu]
    · rw [Function.update_of_ne hu'] at hu
      exact (Option.some_ne_none c hu.symm).elim

-- An abstract run of `N` steps from the root followed by the selection of a goal: the search
-- removes exactly `N + 1` nodes.
private theorem bestFirst_of_reach (allow : Bool) (score : State → P.Plan P.initial → ℝ≥0 → ℝ≥0)
    (h : State → ℝ≥0) (hsc : ∀ s p g, score s p g = g + h s) {N : ℕ}
    {Y : (State → Option ℝ≥0) × (State → Option (ℝ≥0 × Bool))}
    (hR : Reach (P := P) allow h N (Function.update (fun _ => none) P.initial (some 0),
      Function.update (fun _ => none) P.initial (some (0, false))) Y) {k : State} {g : ℝ≥0}
    (hk : Y.1 k = some g) (hmin : ∀ u c, Y.1 u = some c → u ≠ k → g + h k < c + h u)
    (hgoal : P.goal k) :
    (∀ fuel < N + 1, bestFirst P score (.graph allow) fuel = .exhausted) ∧
    ∃ p : P.Plan P.initial, p.endState = k ∧ p.cost = g ∧
      ∀ fuel ≥ N + 1, bestFirst P score (.graph allow) fuel = .success p g := by
  obtain ⟨F', hF', hrun, hex⟩ := run_of_reach allow score h hsc hR _ (rep_initial allow)
  obtain ⟨p, hpe, hpc, hadv⟩ := (rep_advance allow score h hsc hF' hk hmin).2 hgoal
  refine ⟨fun fuel hfuel => ?_, p, hpe, hpc, fun fuel hfuel => ?_⟩
  · rw [bestFirst_eq_run]
    rcases Nat.lt_or_ge fuel N with hlt | hge
    · exact hex fuel hlt
    · rw [show fuel = N + 0 by omega, hrun 0]
      obtain ⟨nodes, reached⟩ := F'
      obtain ⟨n, hn, -⟩ := hF'.2.2.1 k g hk
      rw [BestFirst.run_zero]
      have : nodes.isEmpty = false := List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hn)
      simp [this]
  · rw [bestFirst_eq_run]
    obtain ⟨f, rfl⟩ : ∃ f, fuel = N + (f + 1) := ⟨fuel - N - 1, by omega⟩
    rw [hrun, BestFirst.run_succ, hadv]

end Graph

/-! ### The family -/

-- An arrival that is not better leaves the open costs unchanged.
private theorem enqO_of_not_better {State : Type*} [DecidableEq State] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (j : State) (c : ℝ≥0)
    (h : better r j c = false) : enqO allow o r j c = o := by
  funext u
  simp [enqO, h]

-- An arrival that is not better leaves the table unchanged.
private theorem enqR_of_not_better {State : Type*} [DecidableEq State] (allow : Bool)
    (r : State → Option (ℝ≥0 × Bool)) (j : State) (c : ℝ≥0) (h : better r j c = false) :
    enqR allow r j c = r := by
  funext u
  simp [enqR, h]

-- The addition at a state depends only on the entries of that state.
private theorem enq_congr {State : Type*} [DecidableEq State] (allow : Bool)
    {o o' : State → Option ℝ≥0} {r r' : State → Option (ℝ≥0 × Bool)} {j : State} (c : ℝ≥0)
    (ho : o j = o' j) (hr : r j = r' j) :
    enqO allow o r j c j = enqO allow o' r' j c j ∧ enqR allow r j c j = enqR allow r' j c j := by
  simp [enqO, enqR, better, shut, ho, hr]

-- The moves of the family.
private theorem step_reopenFamily (m : ℕ) (k a : Fin (m + 2)) :
    (reopenFamily m).step k a = if (1 ≤ a.1 ∧ a.1 < k.1) ∨ (k.1 = 1 ∧ a.1 = 0) then a else k :=
  rfl

-- Expanding a state of the family, entry by entry, along a list of distinct actions.
private theorem foldl_family (m : ℕ) (allow : Bool) (k : Fin (m + 2)) (g : ℝ≥0) :
    ∀ (L : List (Fin (m + 2))), L.Nodup →
      ∀ X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool)),
        X.2 k = some (g, true) →
        ∀ u, (L.foldl (fun X a =>
            (enqO allow X.1 X.2 ((reopenFamily m).step k a) (g + (reopenFamily m).stepCost k a),
              enqR allow X.2 ((reopenFamily m).step k a) (g + (reopenFamily m).stepCost k a)))
            X).1 u =
          (if u ∈ L then
            (if (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0) then
              enqO allow X.1 X.2 u (g + (reopenFamily m).stepCost k u) u else X.1 u)
            else X.1 u) ∧
          (L.foldl (fun X a =>
            (enqO allow X.1 X.2 ((reopenFamily m).step k a) (g + (reopenFamily m).stepCost k a),
              enqR allow X.2 ((reopenFamily m).step k a) (g + (reopenFamily m).stepCost k a)))
            X).2 u =
          (if u ∈ L then
            (if (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0) then
              enqR allow X.2 u (g + (reopenFamily m).stepCost k u) u else X.2 u)
            else X.2 u) := by
  intro L
  induction L with
  | nil => intro _ X _ u; exact ⟨rfl, rfl⟩
  | cons a L ih =>
    intro hnd X hk u
    obtain ⟨haL, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    by_cases hv : (1 ≤ a.1 ∧ a.1 < k.1) ∨ (k.1 = 1 ∧ a.1 = 0)
    · have hak : a ≠ k := by
        intro h
        subst h
        omega
      have hs : (reopenFamily m).step k a = a := ite_eq_left hv
      rw [hs]
      have hk' : (enqO allow X.1 X.2 a (g + (reopenFamily m).stepCost k a),
          enqR allow X.2 a (g + (reopenFamily m).stepCost k a)).2 k = some (g, true) := by
        change enqR allow X.2 a _ k = _
        unfold enqR
        rw [ite_eq_right (fun h => hak.symm h.1)]
        exact hk
      obtain ⟨h1, h2⟩ := ih hnd' _ hk' u
      rw [h1, h2]
      by_cases hua : u = a
      · subst hua
        rw [ite_eq_right haL, ite_eq_right haL, ite_eq_left (List.mem_cons_self),
          ite_eq_left (List.mem_cons_self), ite_eq_left hv, ite_eq_left hv]
        exact ⟨rfl, rfl⟩
      · have hX1 : enqO allow X.1 X.2 a (g + (reopenFamily m).stepCost k a) u = X.1 u := by
          unfold enqO
          rw [ite_eq_right (fun h => hua h.1)]
        have hX2 : enqR allow X.2 a (g + (reopenFamily m).stepCost k a) u = X.2 u := by
          unfold enqR
          rw [ite_eq_right (fun h => hua h.1)]
        have hmem : (u ∈ a :: L) ↔ u ∈ L := by simp [hua]
        by_cases huL : u ∈ L
        · rw [ite_eq_left huL, ite_eq_left huL, ite_eq_left (hmem.2 huL),
            ite_eq_left (hmem.2 huL)]
          by_cases hvu : (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0)
          · rw [ite_eq_left hvu, ite_eq_left hvu, ite_eq_left hvu, ite_eq_left hvu]
            exact enq_congr allow _ hX1 hX2
          · rw [ite_eq_right hvu, ite_eq_right hvu, ite_eq_right hvu, ite_eq_right hvu]
            exact ⟨hX1, hX2⟩
        · rw [ite_eq_right huL, ite_eq_right huL, ite_eq_right (fun h => huL (hmem.1 h)),
            ite_eq_right (fun h => huL (hmem.1 h))]
          exact ⟨hX1, hX2⟩
    · have hs : (reopenFamily m).step k a = k := ite_eq_right hv
      rw [hs]
      have hb : better X.2 k (g + (reopenFamily m).stepCost k a) = false := by
        unfold better
        rw [hk]
        simp only [Option.all_some, decide_eq_false_iff_not, not_lt]
        exact le_self_add
      rw [enqO_of_not_better allow X.1 X.2 k _ hb, enqR_of_not_better allow X.2 k _ hb]
      obtain ⟨h1, h2⟩ := ih hnd' X hk u
      rw [h1, h2]
      by_cases hua : u = a
      · subst hua
        rw [ite_eq_right haL, ite_eq_right haL, ite_eq_left (List.mem_cons_self),
          ite_eq_left (List.mem_cons_self), ite_eq_right hv, ite_eq_right hv]
        exact ⟨rfl, rfl⟩
      · have hmem : (u ∈ a :: L) ↔ u ∈ L := by simp [hua]
        by_cases huL : u ∈ L
        · rw [ite_eq_left huL, ite_eq_left huL, ite_eq_left (hmem.2 huL),
            ite_eq_left (hmem.2 huL)]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right huL, ite_eq_right huL, ite_eq_right (fun h => huL (hmem.1 h)),
            ite_eq_right (fun h => huL (hmem.1 h))]
          exact ⟨rfl, rfl⟩

-- Expanding a state of the family, entry by entry.
private theorem absExpand_family (m : ℕ) (allow : Bool) (o : Fin (m + 2) → Option ℝ≥0)
    (r : Fin (m + 2) → Option (ℝ≥0 × Bool)) (k : Fin (m + 2)) (g : ℝ≥0) (u : Fin (m + 2)) :
    (absExpand (P := reopenFamily m) allow o r k g).1 u =
        (if u = k then none
        else if (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0) then
          enqO allow o r u (g + (reopenFamily m).stepCost k u) u else o u) ∧
      (absExpand (P := reopenFamily m) allow o r k g).2 u =
        (if u = k then some (g, true)
        else if (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0) then
          enqR allow r u (g + (reopenFamily m).stepCost k u) u else r u) := by
  have h := foldl_family m allow k g (FinEnum.toList (Fin (m + 2)))
    (FinEnum.nodup_toList) (Function.update o k none, Function.update r k (some (g, true)))
    (Function.update_self _ _ _) u
  have hmem : u ∈ FinEnum.toList (Fin (m + 2)) := FinEnum.mem_toList u
  rw [ite_eq_left hmem, ite_eq_left hmem] at h
  unfold absExpand
  rw [h.1, h.2]
  by_cases huk : u = k
  · subst huk
    have : ¬ ((1 ≤ u.1 ∧ u.1 < u.1) ∨ (u.1 = 1 ∧ u.1 = 0)) := by omega
    have e1 : (if u = u then (none : Option ℝ≥0) else
        (if (1 ≤ u.1 ∧ u.1 < u.1) ∨ (u.1 = 1 ∧ u.1 = 0) then
          enqO allow o r u (g + (reopenFamily m).stepCost u u) u else o u)) = none :=
      ite_eq_left rfl
    have e2 : (if u = u then some (g, true) else
        (if (1 ≤ u.1 ∧ u.1 < u.1) ∨ (u.1 = 1 ∧ u.1 = 0) then
          enqR allow r u (g + (reopenFamily m).stepCost u u) u else r u)) = some (g, true) :=
      ite_eq_left rfl
    rw [e1, e2, ite_eq_right this, ite_eq_right this]
    exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
  · rw [ite_eq_right huk, ite_eq_right huk]
    by_cases hv : (1 ≤ u.1 ∧ u.1 < k.1) ∨ (k.1 = 1 ∧ u.1 = 0)
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      exact enq_congr allow _ (Function.update_of_ne huk _ _) (Function.update_of_ne huk _ _)
    · rw [ite_eq_right hv, ite_eq_right hv, ite_eq_right hv, ite_eq_right hv]
      exact ⟨Function.update_of_ne huk _ _, Function.update_of_ne huk _ _⟩

-- An arrival at a state with no entry opens it.
private theorem enq_none {State : Type*} [DecidableEq State] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (j : State) (c : ℝ≥0)
    (h : r j = none) : enqO allow o r j c j = some c ∧ enqR allow r j c j = some (c, false) := by
  have hb : better r j c = true := by unfold better; rw [h]; rfl
  have hs : shut allow r j = false := by unfold shut; rw [h]; exact Bool.and_false _
  refine ⟨?_, ?_⟩
  · unfold enqO
    rw [ite_eq_left ⟨rfl, hb, hs⟩]
  · unfold enqR
    rw [ite_eq_left ⟨rfl, hb⟩, hs]

-- An arrival strictly better than the entry of a state that is open or may be reopened.
private theorem enq_lt_open {State : Type*} [DecidableEq State] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (j : State) (c x : ℝ≥0)
    (b : Bool) (h : r j = some (x, b)) (hc : c < x) (hcl : (!allow && b) = false) :
    enqO allow o r j c j = some c ∧ enqR allow r j c j = some (c, false) := by
  have hb : better r j c = true := by
    unfold better; rw [h]; exact decide_eq_true hc
  have hs : shut allow r j = false := by unfold shut; rw [h]; exact hcl
  refine ⟨?_, ?_⟩
  · unfold enqO
    rw [ite_eq_left ⟨rfl, hb, hs⟩]
  · unfold enqR
    rw [ite_eq_left ⟨rfl, hb⟩, hs]

-- An arrival strictly better than the entry of a closed state that is not reopened.
private theorem enq_lt_shut {State : Type*} [DecidableEq State] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (j : State) (c x : ℝ≥0)
    (b : Bool) (h : r j = some (x, b)) (hc : c < x) (hcl : (!allow && b) = true) :
    enqO allow o r j c j = o j ∧ enqR allow r j c j = some (c, true) := by
  have hb : better r j c = true := by
    unfold better; rw [h]; exact decide_eq_true hc
  have hs : shut allow r j = true := by unfold shut; rw [h]; exact hcl
  refine ⟨?_, ?_⟩
  · unfold enqO
    rw [ite_eq_right (fun h' => by rw [hs] at h'; exact Bool.noConfusion h'.2.2)]
  · unfold enqR
    rw [ite_eq_left ⟨rfl, hb⟩, hs]

-- An arrival that is not better than the entry of a state.
private theorem enq_ge {State : Type*} [DecidableEq State] (allow : Bool)
    (o : State → Option ℝ≥0) (r : State → Option (ℝ≥0 × Bool)) (j : State) (c x : ℝ≥0)
    (b : Bool) (h : r j = some (x, b)) (hc : x ≤ c) :
    enqO allow o r j c j = o j ∧ enqR allow r j c j = r j := by
  have hb : better r j c = false := by
    unfold better; rw [h]; exact decide_eq_false (not_lt.2 hc)
  rw [enqO_of_not_better allow o r j c hb, enqR_of_not_better allow r j c hb]
  exact ⟨rfl, rfl⟩

-- The cost of a move down to a state `j ≥ 1`.
private theorem stepCost_down (m : ℕ) {k j : Fin (m + 2)} (h : 1 ≤ j.1 ∧ j.1 < k.1) :
    (reopenFamily m).stepCost k j = ((2 ^ k.1 - 2 ^ (j.1 + 1) + (k.1 - j.1) : ℕ) : ℝ≥0) :=
  ite_eq_left h

-- The cost of the move to the goal.
private theorem stepCost_goal (m : ℕ) {k j : Fin (m + 2)} (hk : k.1 = 1) (hj : j.1 = 0) :
    (reopenFamily m).stepCost k j = ((2 ^ (m + 1) + m + 1 : ℕ) : ℝ≥0) := by
  have h1 : ¬ (1 ≤ j.1 ∧ j.1 < k.1) := by omega
  exact (ite_eq_right h1).trans (ite_eq_left ⟨hk, hj⟩)

-- The heuristic at a state `1 ≤ k ≤ m`.
private theorem heur_mid (m : ℕ) {k : Fin (m + 2)} (h : 1 ≤ k.1 ∧ k.1 ≤ m) :
    reopenHeuristic m k = ((2 ^ (k.1 + 1) + 2 * k.1 - 4 : ℕ) : ℝ≥0) :=
  ite_eq_left h

-- The heuristic at the start and at the goal.
private theorem heur_out (m : ℕ) {k : Fin (m + 2)} (h : ¬ (1 ≤ k.1 ∧ k.1 ≤ m)) :
    reopenHeuristic m k = 0 :=
  ite_eq_right h

-- A power of two with a positive exponent is twice the previous one.
private theorem two_pow_pred {a : ℕ} (h : 1 ≤ a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-! ### The zero heuristic -/

-- The abstract frontier of the search with the heuristic `0` after it has expanded the start and
-- the states `m, …, j`.
private def Zc (m j : ℕ)
    (X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))) : Prop :=
  ∀ u : Fin (m + 2),
    (1 ≤ u.1 → u.1 < j → X.1 u = some ((m + 1 - u.1 + 2 ^ j - 2 ^ (u.1 + 1) : ℕ) : ℝ≥0) ∧
      X.2 u = some (((m + 1 - u.1 + 2 ^ j - 2 ^ (u.1 + 1) : ℕ) : ℝ≥0), false)) ∧
    (j ≤ u.1 → X.1 u = none ∧ X.2 u = some (((m + 1 - u.1 : ℕ) : ℝ≥0), true)) ∧
    (u.1 = 0 → j = 1 → X.1 u = some ((2 ^ (m + 1) + 2 * m + 1 : ℕ) : ℝ≥0) ∧
      X.2 u = some (((2 ^ (m + 1) + 2 * m + 1 : ℕ) : ℝ≥0), false)) ∧
    (u.1 = 0 → 2 ≤ j → X.1 u = none ∧ X.2 u = none)

-- The first step of the search with the heuristic `0`: the start is expanded.
private theorem zc_first (m : ℕ) (hm : 1 ≤ m) (allow : Bool) :
    Zc m (m + 1) (absExpand (P := reopenFamily m) allow
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0))
      (Function.update (fun _ => none) (reopenFamily m).initial (some (0, false)))
      (reopenFamily m).initial 0) := by
  intro u
  obtain ⟨h1, h2⟩ := absExpand_family m allow
    (Function.update (fun _ => none) (reopenFamily m).initial (some 0))
    (Function.update (fun _ => none) (reopenFamily m).initial (some (0, false)))
    (reopenFamily m).initial 0 u
  have hinit : ((reopenFamily m).initial : Fin (m + 2)).1 = m + 1 := rfl
  rw [hinit] at h1 h2
  refine ⟨fun hu1 hu2 => ?_, fun hu => ?_, fun hu0 hj => ?_, fun hu0 _ => ?_⟩
  · have hne : u ≠ (reopenFamily m).initial := fun h => by
      rw [h, hinit] at hu2
      omega
    have hv : (1 ≤ u.1 ∧ u.1 < m + 1) ∨ (m + 1 = 1 ∧ u.1 = 0) := Or.inl ⟨hu1, hu2⟩
    rw [ite_eq_right hne, ite_eq_left hv] at h1 h2
    have hr : Function.update (fun _ => (none : Option (ℝ≥0 × Bool))) (reopenFamily m).initial
        (some (0, false)) u = none := by rw [Function.update_of_ne hne]
    obtain ⟨e1, e2⟩ := enq_none allow
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0))
      (Function.update (fun _ => none) (reopenFamily m).initial (some (0, false))) u
      (0 + (reopenFamily m).stepCost (reopenFamily m).initial u) hr
    rw [h1, h2, e1, e2, stepCost_down m (k := (reopenFamily m).initial) (by rw [hinit]; omega),
      hinit, zero_add]
    have hp := Nat.pow_le_pow_right Nat.zero_lt_two (show u.1 + 1 ≤ m + 1 by omega)
    have e : 2 ^ (m + 1) - 2 ^ (u.1 + 1) + (m + 1 - u.1) =
        m + 1 - u.1 + 2 ^ (m + 1) - 2 ^ (u.1 + 1) := by omega
    rw [e]
    exact ⟨rfl, rfl⟩
  · have hu' : u = (reopenFamily m).initial := Fin.ext (by rw [hinit]; omega)
    rw [ite_eq_left hu'] at h1 h2
    rw [h1, h2, hu', hinit, Nat.sub_self, Nat.cast_zero]
    exact ⟨rfl, rfl⟩
  · omega
  · have hne : u ≠ (reopenFamily m).initial := fun h => by
      rw [h, hinit] at hu0
      omega
    have hv : ¬ ((1 ≤ u.1 ∧ u.1 < m + 1) ∨ (m + 1 = 1 ∧ u.1 = 0)) := by omega
    rw [ite_eq_right hne, ite_eq_right hv] at h1 h2
    rw [h1, h2, Function.update_of_ne hne, Function.update_of_ne hne]
    exact ⟨rfl, rfl⟩

-- One step of the search with the heuristic `0` after the state `j ≥ 2`: the state `j - 1` is
-- expanded.
private theorem zc_step (m : ℕ) (allow : Bool) {j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ m + 1)
    {X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))} (hX : Zc m j X) :
    X.1 ⟨j - 1, by omega⟩ = some ((m + 2 - j : ℕ) : ℝ≥0) ∧
    (∀ u c, X.1 u = some c → u ≠ ⟨j - 1, by omega⟩ →
      ((m + 2 - j : ℕ) : ℝ≥0) + 0 < c + 0) ∧
    Zc m (j - 1) (absExpand (P := reopenFamily m) allow X.1 X.2 ⟨j - 1, by omega⟩
      ((m + 2 - j : ℕ) : ℝ≥0)) := by
  set k : Fin (m + 2) := ⟨j - 1, by omega⟩ with hkdef
  have hk1 : k.1 = j - 1 := rfl
  have hpj := two_pow_pred (show 1 ≤ j by omega)
  refine ⟨?_, fun u c hu hne => ?_, fun u => ?_⟩
  · have := (hX k).1 (by omega) (by omega)
    rw [this.1, hk1, show j - 1 + 1 = j by omega,
      show m + 1 - (j - 1) + 2 ^ j - 2 ^ j = m + 2 - j by omega]
  · rcases Nat.lt_or_ge u.1 j with hlt | hge
    · rcases Nat.eq_zero_or_pos u.1 with h0 | hpos
      · rw [((hX u).2.2.2 h0 hj2).1] at hu
        exact (Option.some_ne_none c hu.symm).elim
      · have hne' : u.1 ≠ j - 1 := fun h => hne (Fin.ext h)
        rw [((hX u).1 hpos hlt).1, Option.some.injEq] at hu
        rw [← hu, add_zero, add_zero, Nat.cast_lt]
        have := Nat.pow_le_pow_right Nat.zero_lt_two (show u.1 + 1 ≤ j - 1 by omega)
        omega
    · rw [((hX u).2.1 hge).1] at hu
      exact (Option.some_ne_none c hu.symm).elim
  · obtain ⟨h1, h2⟩ := absExpand_family m allow X.1 X.2 k ((m + 2 - j : ℕ) : ℝ≥0) u
    rw [hk1] at h1 h2
    refine ⟨fun hu1 hu2 => ?_, fun hu => ?_, fun hu0 hj => ?_, fun hu0 hj => ?_⟩
    · -- a state below `j - 1` gets a better arrival
      have hne : u ≠ k := fun h => by rw [h, hk1] at hu2; omega
      have hv : (1 ≤ u.1 ∧ u.1 < j - 1) ∨ (j - 1 = 1 ∧ u.1 = 0) := Or.inl ⟨hu1, hu2⟩
      rw [ite_eq_right hne, ite_eq_left hv] at h1 h2
      have hold := (hX u).1 hu1 (by omega)
      have hp1 := Nat.pow_le_pow_right Nat.zero_lt_two (show u.1 + 1 ≤ j - 1 by omega)
      have hcost : ((m + 2 - j : ℕ) : ℝ≥0) + (reopenFamily m).stepCost k u =
          ((m + 1 - u.1 + 2 ^ (j - 1) - 2 ^ (u.1 + 1) : ℕ) : ℝ≥0) := by
        rw [stepCost_down m (by rw [hk1]; omega), hk1, ← Nat.cast_add]
        congr 1
        omega
      obtain ⟨e1, e2⟩ := enq_lt_open allow X.1 X.2 u
        (((m + 2 - j : ℕ) : ℝ≥0) + (reopenFamily m).stepCost k u) _ false hold.2
        (by
          rw [hcost, Nat.cast_lt]
          have : 0 < 2 ^ (j - 1) := by positivity
          generalize 2 ^ j = J at *
          generalize 2 ^ (j - 1) = A at *
          generalize 2 ^ (u.1 + 1) = U at *
          omega) (Bool.and_false _)
      rw [h1, h2, e1, e2, hcost]
      exact ⟨rfl, rfl⟩
    · rcases Nat.lt_or_ge u.1 j with hlt | hge
      · -- the state `j - 1` itself
        have hu' : u = k := Fin.ext (by rw [hk1]; omega)
        rw [ite_eq_left hu'] at h1 h2
        rw [h1, h2, hu', hk1, show m + 1 - (j - 1) = m + 2 - j by omega]
        exact ⟨rfl, rfl⟩
      · have hne : u ≠ k := fun h => by rw [h, hk1] at hge; omega
        have hv : ¬ ((1 ≤ u.1 ∧ u.1 < j - 1) ∨ (j - 1 = 1 ∧ u.1 = 0)) := by omega
        rw [ite_eq_right hne, ite_eq_right hv] at h1 h2
        rw [h1, h2]
        exact (hX u).2.1 hge
    · -- the goal is reached from the state `1`
      have hne : u ≠ k := fun h => by rw [h, hk1] at hu0; omega
      have hv : (1 ≤ u.1 ∧ u.1 < j - 1) ∨ (j - 1 = 1 ∧ u.1 = 0) := Or.inr ⟨hj, hu0⟩
      rw [ite_eq_right hne, ite_eq_left hv] at h1 h2
      have hold := (hX u).2.2.2 hu0 hj2
      have hcost : ((m + 2 - j : ℕ) : ℝ≥0) + (reopenFamily m).stepCost k u =
          ((2 ^ (m + 1) + 2 * m + 1 : ℕ) : ℝ≥0) := by
        rw [stepCost_goal m (by rw [hk1]; exact hj) hu0, ← Nat.cast_add]
        congr 1
        omega
      obtain ⟨e1, e2⟩ := enq_none allow X.1 X.2 u _ hold.2
      rw [h1, h2, e1, e2, hcost]
      exact ⟨rfl, rfl⟩
    · have hne : u ≠ k := fun h => by rw [h, hk1] at hu0; omega
      have hv : ¬ ((1 ≤ u.1 ∧ u.1 < j - 1) ∨ (j - 1 = 1 ∧ u.1 = 0)) := by omega
      rw [ite_eq_right hne, ite_eq_right hv] at h1 h2
      rw [h1, h2]
      exact (hX u).2.2.2 hu0 hj2

-- The search with the heuristic `0` expands the states `j - 1, …, 1` one after the other.
private theorem zc_run (m : ℕ) (allow : Bool) :
    ∀ j, 1 ≤ j → j ≤ m + 1 →
      ∀ X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool)), Zc m j X →
        ∃ Y, Reach (P := reopenFamily m) allow (fun _ => 0) (j - 1) X Y ∧ Zc m 1 Y := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hj1 hjm X hX
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      exact ⟨X, Reach.refl X, hX⟩
    · obtain ⟨hk, hmin, hnext⟩ := zc_step m allow (j := j + 1) (by omega) hjm hX
      simp only [Nat.add_sub_cancel] at hk hmin hnext
      obtain ⟨Y, hY, hY1⟩ := ih (by omega) (by omega) _ hnext
      refine ⟨Y, ?_, hY1⟩
      rw [show j + 1 - 1 = (j - 1) + 1 by omega]
      exact Reach.step _ _ hk (fun h => by
        have := congrArg Fin.val h
        simp at this; omega) hmin hY

-- A lower bound on the cost of the moves: the least cost to the goal, as a potential.
private def lowCost (m : ℕ) (k : Fin (m + 2)) : ℕ := if k.1 = 0 then 0 else 2 ^ (m + 1) + m + k.1

-- The potential never decreases by more than the cost of a move.
private theorem lowCost_le (m : ℕ) (s : Fin (m + 2)) (a : Fin (m + 2)) :
    (lowCost m s : ℝ≥0) ≤
      (reopenFamily m).stepCost s a + lowCost m ((reopenFamily m).step s a) := by
  by_cases hv1 : 1 ≤ a.1 ∧ a.1 < s.1
  · have hs : (reopenFamily m).step s a = a := ite_eq_left (Or.inl hv1)
    rw [hs, stepCost_down m hv1, ← Nat.cast_add, Nat.cast_le]
    unfold lowCost
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := Nat.pow_le_pow_right Nat.zero_lt_two (show a.1 + 1 ≤ s.1 by omega)
    omega
  · by_cases hv2 : s.1 = 1 ∧ a.1 = 0
    · have hs : (reopenFamily m).step s a = a := ite_eq_left (Or.inr hv2)
      rw [hs, stepCost_goal m hv2.1 hv2.2, ← Nat.cast_add, Nat.cast_le]
      unfold lowCost
      rw [ite_eq_right (by omega), ite_eq_left hv2.2, hv2.1]
    · have hs : (reopenFamily m).step s a = s := ite_eq_right (by tauto)
      rw [hs]
      exact le_add_self

-- The potential bounds the cost of every plan to the goal.
private theorem lowCost_le_cost (m : ℕ) {s : Fin (m + 2)} (p : (reopenFamily m).Plan s)
    (hp : (reopenFamily m).goal p.endState) : (lowCost m s : ℝ≥0) ≤ p.cost := by
  induction p with
  | nil s =>
    change s = 0 at hp
    subst hp
    simp [lowCost, Problem.Plan.cost]
  | cons a tail ih =>
    rename_i s
    change (lowCost m s : ℝ≥0) ≤ (reopenFamily m).stepCost s a + tail.cost
    exact (lowCost_le m s a).trans (add_le_add le_rfl (ih hp))

-- The plan that lowers the state by one at each move, from `n + 1` to the goal.
private theorem exists_plan_down (m : ℕ) :
    ∀ n, n ≤ m → ∀ s : Fin (m + 2), s.1 = n + 1 →
      ∃ p : (reopenFamily m).Plan s, p.endState = 0 ∧
        p.cost = ((n + 2 ^ (m + 1) + m + 1 : ℕ) : ℝ≥0) := by
  intro n
  induction n with
  | zero =>
    intro _ s hs
    refine ⟨.cons (0 : Fin (m + 2)) (.nil _), ?_, ?_⟩
    · exact ite_eq_left (Or.inr ⟨hs, rfl⟩)
    · change (reopenFamily m).stepCost s 0 + 0 = _
      rw [add_zero, stepCost_goal m hs rfl, zero_add]
  | succ n ih =>
    intro hn s hs
    set a : Fin (m + 2) := ⟨n + 1, by omega⟩
    have hv : 1 ≤ a.1 ∧ a.1 < s.1 := by
      change 1 ≤ n + 1 ∧ n + 1 < s.1
      omega
    have hstep : ((reopenFamily m).step s a).1 = n + 1 := by
      rw [show (reopenFamily m).step s a = a from ite_eq_left (Or.inl hv)]
    obtain ⟨q, hq, hc⟩ := ih (by omega) _ hstep
    refine ⟨.cons a q, hq, ?_⟩
    change (reopenFamily m).stepCost s a + q.cost = _
    rw [hc, stepCost_down m hv, ← Nat.cast_add]
    congr 1
    change 2 ^ s.1 - 2 ^ (n + 1 + 1) + (s.1 - (n + 1)) + _ = _
    rw [hs]
    omega

-- The least cost of a plan from a state is at least the potential.
private theorem lowCost_le_optimalCost (m : ℕ) (s : Fin (m + 2)) :
    ((lowCost m s : ℝ≥0) : ℝ≥0∞) ≤ (reopenFamily m).optimalCost s :=
  le_iInf fun p => ENNReal.coe_le_coe.2 (lowCost_le_cost m p.1 p.2)

/-- **On the family, every action costs at least $1$; the heuristic is admissible for every $m$, and
not consistent for $m \ge 2$; the least cost from the start to the goal is $2^{m+1} + 2m + 1$.** For
every natural number $m$, on the family of states $0, \dots, m + 1$ with the heuristic $h$ above:

1. every action costs at least $1$;
2. $h$ is admissible: at every state, $h$ is at most the least cost of a plan from that state to the
   goal, which is the infimum of the costs of these plans, $\infty$ when there is none;
3. for $m \ge 2$, $h$ is not consistent: some state $k$ and action $a$ satisfy
   $c(k, a) + h(k') < h(k)$, where $c(k, a)$ is the cost of $a$ and $k'$ the state it leads to;
4. the least cost of a plan from the start $m + 1$ to the goal $0$ is $2^{m+1} + 2m + 1$.

Source: derived here. Admissible and consistent heuristics are those of J. Pearl, *Heuristics:
Intelligent Search Strategies for Computer Problem Solving*, Addison-Wesley, 1984. -/
theorem reopenFamily_facts (m : ℕ) :
    (∀ s a, 1 ≤ (reopenFamily m).stepCost s a) ∧
    (∀ s, ((reopenHeuristic m s : ℝ≥0) : ℝ≥0∞) ≤ (reopenFamily m).optimalCost s) ∧
    (2 ≤ m → ∃ s a, (reopenFamily m).stepCost s a +
      reopenHeuristic m ((reopenFamily m).step s a) < reopenHeuristic m s) ∧
    (reopenFamily m).optimalCost (reopenFamily m).initial =
      ((2 ^ (m + 1) + 2 * m + 1 : ℕ) : ℝ≥0∞) := by
  refine ⟨fun s a => ?_, fun s => ?_, fun hm => ?_, ?_⟩
  · by_cases hv1 : 1 ≤ a.1 ∧ a.1 < s.1
    · rw [stepCost_down m hv1, ← Nat.cast_one, Nat.cast_le]
      omega
    · by_cases hv2 : s.1 = 1 ∧ a.1 = 0
      · rw [stepCost_goal m hv2.1 hv2.2, ← Nat.cast_one, Nat.cast_le]
        exact Nat.le_add_left _ _
      · have : (reopenFamily m).stepCost s a = 1 := (ite_eq_right hv1).trans (ite_eq_right hv2)
        rw [this]
  · refine le_trans ?_ (lowCost_le_optimalCost m s)
    rw [ENNReal.coe_le_coe]
    by_cases hs : 1 ≤ s.1 ∧ s.1 ≤ m
    · rw [heur_mid m hs, Nat.cast_le]
      unfold lowCost
      rw [ite_eq_right (by omega)]
      have := Nat.pow_le_pow_right Nat.zero_lt_two (show s.1 + 1 ≤ m + 1 by omega)
      generalize 2 ^ (s.1 + 1) = A at *
      generalize 2 ^ (m + 1) = M at *
      omega
    · rw [heur_out m hs]
      positivity
  · let s2 : Fin (m + 2) := ⟨2, by omega⟩
    let s1 : Fin (m + 2) := ⟨1, by omega⟩
    have h1 : s1.1 = 1 := rfl
    have h2 : s2.1 = 2 := rfl
    refine ⟨s2, s1, ?_⟩
    have hv : 1 ≤ s1.1 ∧ s1.1 < s2.1 := by rw [h1, h2]; norm_num
    have hs : (reopenFamily m).step s2 s1 = s1 := by
      rw [step_reopenFamily]
      exact ite_eq_left (Or.inl hv)
    rw [hs, stepCost_down m hv, heur_mid m (by rw [h1]; omega), heur_mid m (by rw [h2]; omega),
      ← Nat.cast_add, Nat.cast_lt, h1, h2]
    norm_num
  · refine le_antisymm ?_ ?_
    · obtain ⟨p, hp, hc⟩ := exists_plan_down m m le_rfl (reopenFamily m).initial rfl
      refine le_trans (Problem.optimalCost_le (P := reopenFamily m) ⟨p, hp⟩) (le_of_eq ?_)
      rw [hc]
      push_cast
      ring
    · have := lowCost_le_optimalCost m (reopenFamily m).initial
      unfold lowCost at this
      rw [ite_eq_right (by simp)] at this
      refine le_trans (le_of_eq ?_) this
      push_cast
      ring

-- The first step of every search on the family: the start is expanded.
private theorem reach_first (m : ℕ) (allow : Bool) (h : Fin (m + 2) → ℝ≥0) {n : ℕ}
    {Y : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))}
    (hY : Reach (P := reopenFamily m) allow h n (absExpand (P := reopenFamily m) allow
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0))
      (Function.update (fun _ => none) (reopenFamily m).initial (some (0, false)))
      (reopenFamily m).initial 0) Y) :
    Reach (P := reopenFamily m) allow h (n + 1)
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0),
        Function.update (fun _ => none) (reopenFamily m).initial (some (0, false))) Y := by
  refine Reach.step _ 0 ?_ (fun hg => ?_) (fun u c hu hne => ?_) hY
  · change Function.update (fun _ => (none : Option ℝ≥0)) (reopenFamily m).initial (some 0)
      (reopenFamily m).initial = some 0
    exact Function.update_self _ _ _
  · have := congrArg Fin.val (show (reopenFamily m).initial = 0 from hg)
    simp at this
  · change Function.update (fun _ => (none : Option ℝ≥0)) (reopenFamily m).initial (some 0) u =
      some c at hu
    rw [Function.update_of_ne hne] at hu
    exact (Option.some_ne_none c hu.symm).elim

-- A run of the abstract search on the family that ends with the goal as its unique open state of
-- least score.
private theorem family_result (m : ℕ) (allow : Bool)
    (score : Fin (m + 2) → (reopenFamily m).Plan (reopenFamily m).initial → ℝ≥0 → ℝ≥0)
    (h : Fin (m + 2) → ℝ≥0) (hsc : ∀ s p g, score s p g = g + h s) {N : ℕ}
    {Y : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))}
    (hR : Reach (P := reopenFamily m) allow h N
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0),
        Function.update (fun _ => none) (reopenFamily m).initial (some (0, false))) Y)
    {c : ℝ≥0} (hk : Y.1 0 = some c) (hmin : ∀ u c', Y.1 u = some c' → u ≠ 0 → c + h 0 < c' + h u) :
    (∀ fuel < N + 1, bestFirst (reopenFamily m) score (.graph allow) fuel = .exhausted) ∧
    ∃ sol : (reopenFamily m).Solution (reopenFamily m).initial, sol.1.cost = c ∧
      ∀ fuel ≥ N + 1,
        bestFirst (reopenFamily m) score (.graph allow) fuel = .success sol.1 sol.1.cost := by
  obtain ⟨hex, p, hpe, hpc, hsucc⟩ :=
    bestFirst_of_reach (P := reopenFamily m) allow score h hsc hR hk hmin rfl
  refine ⟨hex, ⟨p, hpe⟩, hpc, fun fuel hfuel => ?_⟩
  rw [hsucc fuel hfuel, hpc]

/-! ### No reopening -/

-- The abstract frontier of the search with the heuristic and without reopening after it has
-- expanded the start and the states `1, …, j`.
private def Zb (m j : ℕ)
    (X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))) : Prop :=
  ∀ u : Fin (m + 2),
    (u.1 = m + 1 → X.1 u = none ∧ X.2 u = some (0, true)) ∧
    (j < u.1 → u.1 ≤ m →
      X.1 u = some ((m + 1 - u.1 + 2 ^ (m + 1) - 2 ^ (u.1 + 1) : ℕ) : ℝ≥0) ∧
      X.2 u = some (((m + 1 - u.1 + 2 ^ (m + 1) - 2 ^ (u.1 + 1) : ℕ) : ℝ≥0), false)) ∧
    (1 ≤ u.1 → u.1 ≤ j → X.1 u = none ∧ ∃ x, X.2 u = some (x, true)) ∧
    (u.1 = 0 → j = 0 → X.1 u = none ∧ X.2 u = none) ∧
    (u.1 = 0 → 1 ≤ j → X.1 u = some ((2 ^ (m + 2) + 2 * m - 3 : ℕ) : ℝ≥0) ∧
      X.2 u = some (((2 ^ (m + 2) + 2 * m - 3 : ℕ) : ℝ≥0), false))

-- After the start is expanded.
private theorem zb_first (m : ℕ) (hm : 1 ≤ m) :
    Zb m 0 (absExpand (P := reopenFamily m) false
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0))
      (Function.update (fun _ => none) (reopenFamily m).initial (some (0, false)))
      (reopenFamily m).initial 0) := by
  have hZ := zc_first m hm false
  intro u
  refine ⟨fun hu => ?_, fun _ hu2 => ?_, fun hu1 hu2 => by omega, fun hu0 _ => ?_,
    fun _ h => by omega⟩
  · have := (hZ u).2.1 (by omega)
    rw [hu, Nat.sub_self, Nat.cast_zero] at this
    exact this
  · exact (hZ u).1 (by omega) (by omega)
  · exact (hZ u).2.2.2 hu0 (by omega)

-- One step of the search without reopening after the state `j < m`: the state `j + 1` is
-- expanded.
private theorem zb_step (m : ℕ) {j : ℕ} (hjm : j < m)
    {X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))} (hX : Zb m j X) :
    X.1 ⟨j + 1, by omega⟩ = some ((m - j + 2 ^ (m + 1) - 2 ^ (j + 2) : ℕ) : ℝ≥0) ∧
    (∀ u c, X.1 u = some c → u ≠ ⟨j + 1, by omega⟩ →
      ((m - j + 2 ^ (m + 1) - 2 ^ (j + 2) : ℕ) : ℝ≥0) + reopenHeuristic m ⟨j + 1, by omega⟩ <
        c + reopenHeuristic m u) ∧
    Zb m (j + 1) (absExpand (P := reopenFamily m) false X.1 X.2 ⟨j + 1, by omega⟩
      ((m - j + 2 ^ (m + 1) - 2 ^ (j + 2) : ℕ) : ℝ≥0)) := by
  set k : Fin (m + 2) := ⟨j + 1, by omega⟩ with hkdef
  have hk1 : k.1 = j + 1 := rfl
  have hpm : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hpj : 2 ^ (j + 2) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hp4 : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine ⟨?_, fun u c hu hne => ?_, fun u => ?_⟩
  · have := (hX k).2.1 (by omega) (by omega)
    rw [this.1, hk1, show m + 1 - (j + 1) = m - j by omega]
  · rw [heur_mid m (by rw [hk1]; omega), hk1]
    rcases Nat.eq_zero_or_pos u.1 with h0 | hpos
    · -- the goal
      rcases Nat.eq_zero_or_pos j with hj0 | hj1
      · rw [((hX u).2.2.2.1 h0 hj0).1] at hu
        exact (Option.some_ne_none c hu.symm).elim
      · rw [((hX u).2.2.2.2 h0 hj1).1, Option.some.injEq] at hu
        rw [← hu, heur_out m (by omega), add_zero, ← Nat.cast_add, Nat.cast_lt]
        generalize 2 ^ (m + 2) = A at *
        generalize 2 ^ (m + 1) = M at *
        generalize 2 ^ (j + 1 + 1) = J at *
        generalize 2 ^ (j + 2) = J' at *
        omega
    · rcases Nat.lt_or_ge j u.1 with hlt | hge
      · rcases Nat.lt_or_ge m u.1 with hum | hum
        · rw [((hX u).1 (by omega)).1] at hu
          exact (Option.some_ne_none c hu.symm).elim
        · have hne' : u.1 ≠ j + 1 := fun h => hne (Fin.ext h)
          rw [((hX u).2.1 hlt hum).1, Option.some.injEq] at hu
          rw [← hu, heur_mid m ⟨hpos, hum⟩, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt]
          have hu4 : 2 ^ (u.1 + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          have hu5 : 2 ^ (j + 2) ≤ 2 ^ (u.1 + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          rw [show j + 1 + 1 = j + 2 by omega]
          generalize 2 ^ (m + 1) = M at *
          generalize 2 ^ (j + 2) = J at *
          generalize 2 ^ (u.1 + 1) = U at *
          omega
      · rw [((hX u).2.2.1 hpos hge).1] at hu
        exact (Option.some_ne_none c hu.symm).elim
  · obtain ⟨h1, h2⟩ := absExpand_family m false X.1 X.2 k
      ((m - j + 2 ^ (m + 1) - 2 ^ (j + 2) : ℕ) : ℝ≥0) u
    rw [hk1] at h1 h2
    by_cases huk : u = k
    · -- the expanded state is closed
      rw [ite_eq_left huk] at h1 h2
      have hu1 : u.1 = j + 1 := by rw [huk]
      refine ⟨fun h => by omega, fun h _ => by omega, fun _ _ => ⟨h1, _, h2⟩, fun h => by omega,
        fun h => by omega⟩
    · rw [ite_eq_right huk] at h1 h2
      have hne : u.1 ≠ j + 1 := fun h => huk (Fin.ext h)
      refine ⟨fun hu => ?_, fun hu1 hu2 => ?_, fun hu1 hu2 => ?_, fun _ h => by omega,
        fun hu0 _ => ?_⟩
      · rw [ite_eq_right (by omega)] at h1 h2
        rw [h1, h2]
        exact (hX u).1 hu
      · rw [ite_eq_right (by omega)] at h1 h2
        rw [h1, h2]
        exact (hX u).2.1 (by omega) hu2
      · -- a closed state below stays closed
        have hv : (1 ≤ u.1 ∧ u.1 < j + 1) ∨ (j + 1 = 1 ∧ u.1 = 0) := Or.inl ⟨hu1, by omega⟩
        rw [ite_eq_left hv] at h1 h2
        obtain ⟨ho, x, hx⟩ := (hX u).2.2.1 hu1 (by omega)
        by_cases hlt : ((m - j + 2 ^ (m + 1) - 2 ^ (j + 2) : ℕ) : ℝ≥0) +
            (reopenFamily m).stepCost k u < x
        · obtain ⟨e1, e2⟩ := enq_lt_shut false X.1 X.2 u _ x true hx hlt rfl
          rw [h1, h2, e1, e2]
          exact ⟨ho, _, rfl⟩
        · obtain ⟨e1, e2⟩ := enq_ge false X.1 X.2 u _ x true hx (not_lt.1 hlt)
          rw [h1, h2, e1, e2]
          exact ⟨ho, x, hx⟩
      · rcases Nat.eq_zero_or_pos j with hj0 | hj1
        · -- the goal is reached from the state `1`
          subst hj0
          have hv : (1 ≤ u.1 ∧ u.1 < 0 + 1) ∨ (0 + 1 = 1 ∧ u.1 = 0) := Or.inr ⟨rfl, hu0⟩
          rw [ite_eq_left hv] at h1 h2
          have hold := (hX u).2.2.2.1 hu0 rfl
          have hcost : ((m - 0 + 2 ^ (m + 1) - 2 ^ (0 + 2) : ℕ) : ℝ≥0) +
              (reopenFamily m).stepCost k u = ((2 ^ (m + 2) + 2 * m - 3 : ℕ) : ℝ≥0) := by
            rw [stepCost_goal m hk1 hu0, ← Nat.cast_add]
            congr 1
            generalize 2 ^ (m + 2) = A at *
            generalize 2 ^ (m + 1) = M at *
            norm_num at hp4 hpj ⊢
            omega
          obtain ⟨e1, e2⟩ := enq_none false X.1 X.2 u _ hold.2
          rw [h1, h2, e1, e2, hcost]
          exact ⟨rfl, rfl⟩
        · have hv : ¬ ((1 ≤ u.1 ∧ u.1 < j + 1) ∨ (j + 1 = 1 ∧ u.1 = 0)) := by omega
          rw [ite_eq_right hv] at h1 h2
          rw [h1, h2]
          exact (hX u).2.2.2.2 hu0 hj1

-- The search without reopening expands the states `j + 1, …, m` one after the other.
private theorem zb_run (m : ℕ) (hm : 1 ≤ m) :
    ∀ d j, j + d = m →
      ∀ X : (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool)), Zb m j X →
        ∃ Y, Reach (P := reopenFamily m) false (reopenHeuristic m) d X Y ∧ Zb m m Y := by
  intro d
  induction d with
  | zero =>
    intro j hj X hX
    rw [add_zero] at hj
    subst hj
    exact ⟨X, Reach.refl X, hX⟩
  | succ d ih =>
    intro j hj X hX
    obtain ⟨hk, hmin, hnext⟩ := zb_step m (j := j) (by omega) hX
    obtain ⟨Y, hY, hYm⟩ := ih (j + 1) (by omega) _ hnext
    exact ⟨Y, Reach.step _ _ hk (fun h => by
      have := congrArg Fin.val h
      simp at this) hmin hY, hYm⟩

/-! ### Reopening -/

-- The abstract frontiers of the family.
private abbrev St (m : ℕ) := (Fin (m + 2) → Option ℝ≥0) × (Fin (m + 2) → Option (ℝ≥0 × Bool))

-- The cost of the move from `q` down to `l`.
private def cDown (q l : ℕ) : ℕ := 2 ^ q - 2 ^ (l + 1) + (q - l)

-- The heuristic at `l`.
private def hNat (l : ℕ) : ℕ := 2 ^ (l + 1) + 2 * l - 4

-- The cost of the move to the goal.
private def bGoal (m : ℕ) : ℕ := 2 ^ (m + 1) + m + 1

-- The frontier just before the state `q ≤ m` is removed at cost `y` by the search with reopening.
private def Pre (m q y : ℕ) (X : St m) : Prop :=
  ∀ u : Fin (m + 2),
    (u.1 = q → X.1 u = some (y : ℝ≥0) ∧ X.2 u = some ((y : ℝ≥0), false)) ∧
    (1 ≤ u.1 → u.1 < q → X.1 u = none ∧ (X.2 u = none ∨
      ∃ (c : ℝ≥0) (b : Bool), X.2 u = some (c, b) ∧ ((y + cDown q u.1 : ℕ) : ℝ≥0) < c)) ∧
    (u.1 = 0 → (X.1 u = none ∧ X.2 u = none) ∨ ∃ c : ℕ, X.1 u = some (c : ℝ≥0) ∧
      X.2 u = some ((c : ℝ≥0), false) ∧ y + bGoal m + 2 ^ q + q - 1 ≤ c) ∧
    (q < u.1 → ∀ c, X.1 u = some c → ((y + hNat q : ℕ) : ℝ≥0) < c + reopenHeuristic m u)

-- What the frontier must satisfy below and above the state `q` for its children to be processed.
private def BaseC (m q y : ℕ) (X : St m) : Prop :=
  ∀ u : Fin (m + 2),
    (1 ≤ u.1 → u.1 < q → X.1 u = none ∧ (X.2 u = none ∨
      ∃ (c : ℝ≥0) (b : Bool), X.2 u = some (c, b) ∧ ((y + cDown q u.1 : ℕ) : ℝ≥0) < c)) ∧
    (u.1 = 0 → (X.1 u = none ∧ X.2 u = none) ∨ ∃ c : ℕ, X.1 u = some (c : ℝ≥0) ∧
      X.2 u = some ((c : ℝ≥0), false) ∧ y + bGoal m + 2 ^ q + q - 1 ≤ c) ∧
    (q < u.1 → ∀ c, X.1 u = some c →
      ((y + 2 ^ q + 2 * q - 5 : ℕ) : ℝ≥0) < c + reopenHeuristic m u)

-- The frontier `X'` after the state `q` was expanded at cost `y` from `X` and its children
-- `1, …, l` were processed.
private def Mid (m q y l : ℕ) (X X' : St m) : Prop :=
  ∀ u : Fin (m + 2),
    (u.1 = q → X'.1 u = none ∧ X'.2 u = some ((y : ℝ≥0), true)) ∧
    (l < u.1 → u.1 < q → X'.1 u = some ((y + cDown q u.1 : ℕ) : ℝ≥0) ∧
      X'.2 u = some (((y + cDown q u.1 : ℕ) : ℝ≥0), false)) ∧
    (1 ≤ u.1 → u.1 ≤ l → X'.1 u = none ∧
      X'.2 u = some (((y + cDown q l + l - u.1 : ℕ) : ℝ≥0), true)) ∧
    (u.1 = 0 → l = 0 → X'.1 u = X.1 u ∧ X'.2 u = X.2 u) ∧
    (u.1 = 0 → 1 ≤ l → X'.1 u = some ((y + cDown q l + l - 1 + bGoal m : ℕ) : ℝ≥0) ∧
      X'.2 u = some (((y + cDown q l + l - 1 + bGoal m : ℕ) : ℝ≥0), false)) ∧
    (q < u.1 → X'.1 u = X.1 u ∧ X'.2 u = X.2 u)

-- The frontier `X'` after the state `q` was processed at cost `y` from `X`.
private def Post (m q y : ℕ) (X X' : St m) : Prop :=
  ∀ u : Fin (m + 2),
    (1 ≤ u.1 → u.1 ≤ q → X'.1 u = none ∧ X'.2 u = some (((y + q - u.1 : ℕ) : ℝ≥0), true)) ∧
    (u.1 = 0 → X'.1 u = some ((y + q - 1 + bGoal m : ℕ) : ℝ≥0) ∧
      X'.2 u = some (((y + q - 1 + bGoal m : ℕ) : ℝ≥0), false)) ∧
    (q < u.1 → X'.1 u = X.1 u ∧ X'.2 u = X.2 u)

-- The heuristic at a state `1 ≤ l ≤ m`, through `hNat`.
private theorem heur_hNat (m : ℕ) {u : Fin (m + 2)} (h : 1 ≤ u.1 ∧ u.1 ≤ m) :
    reopenHeuristic m u = (hNat u.1 : ℝ≥0) :=
  heur_mid m h

-- The cost of a move down, through `cDown`.
private theorem stepCost_cDown (m : ℕ) {k j : Fin (m + 2)} (h : 1 ≤ j.1 ∧ j.1 < k.1) :
    (reopenFamily m).stepCost k j = (cDown k.1 j.1 : ℝ≥0) :=
  stepCost_down m h

-- Expanding the state `2 ≤ q ≤ m + 1` opens the states `1, …, q - 1` and keeps the entry of `0`.
private theorem expand_mid (m : ℕ) {q y : ℕ} (hi2 : 2 ≤ q) (him : q ≤ m + 1) {X : St m}
    (hB : BaseC m q y X) :
    Mid m q y 0 X (absExpand (P := reopenFamily m) true X.1 X.2 ⟨q, by omega⟩ (y : ℝ≥0)) := by
  set k : Fin (m + 2) := ⟨q, by omega⟩
  have hk1 : k.1 = q := rfl
  intro u
  obtain ⟨h1, h2⟩ := absExpand_family m true X.1 X.2 k (y : ℝ≥0) u
  rw [hk1] at h1 h2
  by_cases huk : u = k
  · rw [ite_eq_left huk] at h1 h2
    have hu1 : u.1 = q := by rw [huk]
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ h => by omega, fun h h' => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right huk] at h1 h2
    have hne : u.1 ≠ q := fun h => huk (Fin.ext h)
    refine ⟨fun h => absurd h hne, fun hu1 hu2 => ?_, fun h h' => by omega, fun hu0 _ => ?_,
      fun _ h => by omega, fun hu => ?_⟩
    · have hv : (1 ≤ u.1 ∧ u.1 < q) ∨ (q = 1 ∧ u.1 = 0) := Or.inl ⟨by omega, hu2⟩
      rw [ite_eq_left hv] at h1 h2
      have hcost : (y : ℝ≥0) + (reopenFamily m).stepCost k u = ((y + cDown q u.1 : ℕ) : ℝ≥0) := by
        rw [stepCost_cDown m (by rw [hk1]; omega), hk1, Nat.cast_add]
      rw [h1, h2, hcost]
      rcases ((hB u).1 (by omega) hu2).2 with hn | ⟨c, b, hc, hlt⟩
      · obtain ⟨e1, e2⟩ := enq_none true X.1 X.2 u _ hn
        rw [e1, e2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨e1, e2⟩ := enq_lt_open true X.1 X.2 u _ c b hc hlt rfl
        rw [e1, e2]
        exact ⟨rfl, rfl⟩
    · have hv : ¬ ((1 ≤ u.1 ∧ u.1 < q) ∨ (q = 1 ∧ u.1 = 0)) := by omega
      rw [ite_eq_right hv] at h1 h2
      exact ⟨h1, h2⟩
    · have hv : ¬ ((1 ≤ u.1 ∧ u.1 < q) ∨ (q = 1 ∧ u.1 = 0)) := by omega
      rw [ite_eq_right hv] at h1 h2
      exact ⟨h1, h2⟩

-- Before the state `q` is removed, it is the unique open state of least score.
private theorem pre_select (m : ℕ) {q y : ℕ} (hi1 : 1 ≤ q) (him : q ≤ m) {X : St m}
    (hP : Pre m q y X) :
    X.1 ⟨q, by omega⟩ = some (y : ℝ≥0) ∧
    ∀ u c, X.1 u = some c → u ≠ ⟨q, by omega⟩ →
      (y : ℝ≥0) + reopenHeuristic m ⟨q, by omega⟩ < c + reopenHeuristic m u := by
  refine ⟨((hP ⟨q, by omega⟩).1 rfl).1, fun u c hu hne => ?_⟩
  have hne' : u.1 ≠ q := fun h => hne (Fin.ext h)
  rw [heur_hNat m (u := ⟨q, by omega⟩) ⟨hi1, him⟩, ← Nat.cast_add]
  dsimp only
  rcases Nat.lt_or_ge q u.1 with hlt | hge
  · exact (hP u).2.2.2 hlt c hu
  · rcases Nat.eq_zero_or_pos u.1 with h0 | hpos
    · rcases (hP u).2.2.1 h0 with ⟨hn, _⟩ | ⟨c', hc', _, hle⟩
      · rw [hn] at hu
        exact (Option.some_ne_none c hu.symm).elim
      · rw [hc', Option.some.injEq] at hu
        rw [← hu, heur_out m (by omega), add_zero, Nat.cast_lt]
        have hp := Nat.pow_le_pow_right Nat.zero_lt_two (show q + 1 ≤ m + 1 by omega)
        have hp2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
        unfold hNat bGoal at *
        generalize 2 ^ (q + 1) = A at *
        generalize 2 ^ (m + 1) = M at *
        generalize 2 ^ q = Q at *
        omega
    · rw [((hP u).2.1 hpos (by omega)).1] at hu
      exact (Option.some_ne_none c hu.symm).elim

-- The conditions before the state `q ≥ 2` include those for processing its children.
private theorem pre_base (m : ℕ) {q y : ℕ} (hi2 : 2 ≤ q) {X : St m} (hP : Pre m q y X) :
    BaseC m q y X := by
  intro u
  refine ⟨(hP u).2.1, (hP u).2.2.1, fun hu c hc => lt_of_le_of_lt ?_ ((hP u).2.2.2 hu c hc)⟩
  rw [Nat.cast_le]
  unfold hNat
  have hp2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  have hp : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right Nat.zero_lt_two hi2
  generalize 2 ^ (q + 1) = A at *
  generalize 2 ^ q = Q at *
  omega

-- After the children `1, …, l` of `q`, the child `l + 1` is about to be removed.
private theorem chain_pre (m : ℕ) {q y l : ℕ} (hl : l + 1 ≤ q - 1) (him : q ≤ m + 1)
    {X X' : St m} (hB : BaseC m q y X) (hM : Mid m q y l X X') :
    Pre m (l + 1) (y + cDown q (l + 1)) X' := by
  intro u
  have hpi : 2 ^ (l + 2) ≤ 2 ^ q := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hpl : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by rw [pow_succ]; ring
  have hL1 : 2 ≤ 2 ^ (l + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine ⟨fun hu => ?_, fun hu1 hu2 => ?_, fun hu0 => ?_, fun hu c hc => ?_⟩
  · have := (hM u).2.1 (by omega) (by omega)
    rw [hu] at this
    exact this
  · obtain ⟨ho, hr⟩ := (hM u).2.2.1 hu1 (by omega)
    refine ⟨ho, Or.inr ⟨_, true, hr, ?_⟩⟩
    rw [Nat.cast_lt]
    have hpu : 2 ^ (u.1 + 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hpu' : 0 < 2 ^ (u.1 + 1) := by positivity
    unfold cDown
    rw [show l + 1 + 1 = l + 2 by omega]
    generalize 2 ^ q = Q at *
    generalize 2 ^ (l + 2) = L2 at *
    generalize 2 ^ (l + 1) = L1 at *
    generalize 2 ^ (u.1 + 1) = U at *
    omega
  · rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · obtain ⟨h1, h2⟩ := (hM u).2.2.2.1 hu0 hl0
      rw [h1, h2]
      rcases (hB u).2.1 hu0 with hn | ⟨c, hc1, hc2, hle⟩
      · exact Or.inl hn
      · refine Or.inr ⟨c, hc1, hc2, ?_⟩
        subst hl0
        have hp4 : 4 ≤ 2 ^ q := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ q := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        unfold cDown at *
        norm_num at hpi hpl ⊢
        generalize 2 ^ q = Q at *
        omega
    · obtain ⟨h1, h2⟩ := (hM u).2.2.2.2.1 hu0 hl1
      refine Or.inr ⟨_, h1, h2, ?_⟩
      unfold cDown
      rw [show l + 1 + 1 = l + 2 by omega]
      generalize 2 ^ q = Q at *
      generalize 2 ^ (l + 2) = L2 at *
      generalize 2 ^ (l + 1) = L1 at *
      omega
  · rcases Nat.lt_or_ge u.1 q with hui | hui
    · obtain ⟨h1, -⟩ := (hM u).2.1 (by omega) hui
      rw [h1, Option.some.injEq] at hc
      rw [← hc, heur_hNat m ⟨by omega, by omega⟩, ← Nat.cast_add, Nat.cast_lt]
      have hpu : 2 ^ (u.1 + 1) ≤ 2 ^ q := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hpu' : 2 ^ (l + 2) ≤ 2 ^ (u.1 + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      unfold cDown hNat
      rw [show l + 1 + 1 = l + 2 by omega]
      generalize 2 ^ q = Q at *
      generalize 2 ^ (l + 2) = L2 at *
      generalize 2 ^ (l + 1) = L1 at *
      generalize 2 ^ (u.1 + 1) = U at *
      omega
    · rcases Nat.eq_or_lt_of_le hui with heq | hgt
      · rw [((hM u).1 heq.symm).1] at hc
        exact (Option.some_ne_none c hc.symm).elim
      · rw [((hM u).2.2.2.2.2 hgt).1] at hc
        refine lt_of_le_of_lt ?_ ((hB u).2.2 hgt c hc)
        rw [Nat.cast_le]
        unfold cDown hNat
        rw [show l + 1 + 1 = l + 2 by omega]
        generalize 2 ^ q = Q at *
        generalize 2 ^ (l + 2) = L2 at *
        generalize 2 ^ (l + 1) = L1 at *
        omega

-- After the child `l + 1` of `q` has been processed.
private theorem chain_post (m : ℕ) {q y l : ℕ} (hl : l + 1 ≤ q - 1) {X X' X'' : St m}
    (hM : Mid m q y l X X') (hP : Post m (l + 1) (y + cDown q (l + 1)) X' X'') :
    Mid m q y (l + 1) X X'' := by
  intro u
  refine ⟨fun hu => ?_, fun hu1 hu2 => ?_, fun hu1 hu2 => (hP u).1 hu1 hu2, fun _ h => by omega,
    fun hu0 _ => (hP u).2.1 hu0, fun hu => ?_⟩
  · obtain ⟨e1, e2⟩ := (hP u).2.2 (by omega)
    rw [e1, e2]
    exact (hM u).1 hu
  · obtain ⟨e1, e2⟩ := (hP u).2.2 (by omega)
    rw [e1, e2]
    exact (hM u).2.1 (by omega) hu2
  · obtain ⟨e1, e2⟩ := (hP u).2.2 (by omega)
    rw [e1, e2]
    exact (hM u).2.2.2.2.2 hu

-- After the last child `q - 1` of `q ≤ m`, the state `q` has been processed.
private theorem mid_post (m : ℕ) {q y : ℕ} (hi2 : 2 ≤ q) {X X' : St m}
    (hM : Mid m q y (q - 1) X X') : Post m q y X X' := by
  have hc : cDown q (q - 1) = 1 := by
    unfold cDown
    rw [show q - 1 + 1 = q by omega]
    omega
  intro u
  refine ⟨fun hu1 hu2 => ?_, fun hu0 => ?_, fun hu => (hM u).2.2.2.2.2 hu⟩
  · rcases Nat.eq_or_lt_of_le hu2 with heq | hlt
    · rw [heq, Nat.add_sub_cancel]
      exact (hM u).1 heq
    · have := (hM u).2.2.1 hu1 (by omega)
      rw [hc, show y + 1 + (q - 1) - u.1 = y + q - u.1 by omega] at this
      exact this
  · have := (hM u).2.2.2.2.1 hu0 (by omega)
    rw [hc, show y + 1 + (q - 1) - 1 = y + q - 1 by omega] at this
    exact this

-- The state `1` is processed in one step.
private theorem e_one (m : ℕ) (hm : 1 ≤ m) {y : ℕ} {X : St m} (hP : Pre m 1 y X) :
    Post m 1 y X (absExpand (P := reopenFamily m) true X.1 X.2 ⟨1, by omega⟩ (y : ℝ≥0)) := by
  set k : Fin (m + 2) := ⟨1, by omega⟩
  have hk1 : k.1 = 1 := rfl
  intro u
  obtain ⟨h1, h2⟩ := absExpand_family m true X.1 X.2 k (y : ℝ≥0) u
  rw [hk1] at h1 h2
  by_cases huk : u = k
  · rw [ite_eq_left huk] at h1 h2
    have hu1 : u.1 = 1 := by rw [huk]
    refine ⟨fun _ _ => ⟨h1, ?_⟩, fun h => by omega, fun h => by omega⟩
    rw [h2, hu1, Nat.add_sub_cancel]
  · rw [ite_eq_right huk] at h1 h2
    have hne : u.1 ≠ 1 := fun h => huk (Fin.ext h)
    refine ⟨fun h h' => by omega, fun hu0 => ?_, fun hu => ?_⟩
    · have hv : (1 ≤ u.1 ∧ u.1 < 1) ∨ (1 = 1 ∧ u.1 = 0) := Or.inr ⟨rfl, hu0⟩
      rw [ite_eq_left hv] at h1 h2
      have hcost : (y : ℝ≥0) + (reopenFamily m).stepCost k u =
          ((y + 1 - 1 + bGoal m : ℕ) : ℝ≥0) := by
        rw [stepCost_goal m hk1 hu0, Nat.add_sub_cancel]
        unfold bGoal
        push_cast
        ring
      rw [h1, h2, hcost]
      rcases (hP u).2.2.1 hu0 with ⟨_, hn⟩ | ⟨c, _, hc2, hle⟩
      · obtain ⟨e1, e2⟩ := enq_none true X.1 X.2 u _ hn
        rw [e1, e2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨e1, e2⟩ := enq_lt_open true X.1 X.2 u ((y + 1 - 1 + bGoal m : ℕ) : ℝ≥0) _
          false hc2 (by rw [Nat.cast_lt]; norm_num at hle; omega) rfl
        rw [e1, e2]
        exact ⟨rfl, rfl⟩
    · have hv : ¬ ((1 ≤ u.1 ∧ u.1 < 1) ∨ (1 = 1 ∧ u.1 = 0)) := by omega
      rw [ite_eq_right hv] at h1 h2
      exact ⟨h1, h2⟩

-- What processing the state `l` takes: `2 ^ (l - 1)` steps from `Pre` to `Post`.
private def Processes (m l : ℕ) : Prop :=
  ∀ y (X : St m), Pre m l y X → ∃ X', Reach (P := reopenFamily m) true (reopenHeuristic m)
    (2 ^ (l - 1)) X X' ∧ Post m l y X X'

-- The children `1, …, l` of `2 ≤ q ≤ m + 1` are processed in `2 ^ l - 1` steps.
private theorem chain (m : ℕ) {q y : ℕ} (hi2 : 2 ≤ q) (him : q ≤ m + 1)
    (hE : ∀ l, 1 ≤ l → l < q → Processes m l) {X X₁ : St m} (hB : BaseC m q y X)
    (h₁ : Mid m q y 0 X X₁) :
    ∀ l, l ≤ q - 1 → ∃ X', Reach (P := reopenFamily m) true (reopenHeuristic m) (2 ^ l - 1)
      X₁ X' ∧ Mid m q y l X X' := by
  intro l
  induction l with
  | zero => intro _; exact ⟨X₁, Reach.refl X₁, h₁⟩
  | succ l ih =>
    intro hl
    obtain ⟨X', hR, hM⟩ := ih (by omega)
    obtain ⟨X'', hR', hP⟩ := hE (l + 1) (by omega) (by omega) _ X' (chain_pre m hl him hB hM)
    refine ⟨X'', ?_, chain_post m hl hM hP⟩
    have := hR.trans hR'
    rw [Nat.add_sub_cancel] at this
    have hp : 2 ^ (l + 1) - 1 = 2 ^ l - 1 + 2 ^ l := by
      have : 0 < 2 ^ l := by positivity
      rw [pow_succ]
      omega
    rw [hp]
    exact this

-- Every state `1 ≤ q ≤ m` is processed in `2 ^ (q - 1)` steps.
private theorem processes (m : ℕ) (hm : 1 ≤ m) : ∀ q, 1 ≤ q → q ≤ m → Processes m q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hi1 him y X hP
    obtain ⟨hk, hmin⟩ := pre_select m hi1 him hP
    have hg : ¬ (reopenFamily m).goal ⟨q, by omega⟩ := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    rcases Nat.eq_or_lt_of_le hi1 with h1 | h2
    · subst h1
      refine ⟨_, ?_, e_one m hm hP⟩
      exact Reach.step _ _ hk hg hmin (Reach.refl _)
    · have hB := pre_base m h2 hP
      obtain ⟨X', hR, hM⟩ := chain m h2 (by omega)
        (fun l hl1 hli => ih l hli hl1 (by omega)) hB (expand_mid m h2 (by omega) hB)
        (q - 1) le_rfl
      refine ⟨X', ?_, mid_post m h2 hM⟩
      have hp : 2 ^ (q - 1) = (2 ^ (q - 1) - 1) + 1 := by
        have : 0 < 2 ^ (q - 1) := by positivity
        omega
      rw [hp]
      exact Reach.step _ _ hk hg hmin hR

/-- **On the family, A\* graph search with reopening, the heuristic above and ties broken by
earliest insertion removes exactly $2^m + 1$ nodes and returns a plan of least cost, for every
$m \ge 1$.** Let $m \ge 1$ and run best-first graph search with reopening on the family of states
$0, \dots, m + 1$, with the score $g + h(k)$ for a node of cost $g$ so far at state $k$, where $h$
is the heuristic above. At each step the search removes an open node of least score, the earliest
inserted among those; it returns the node's plan if its state is the goal, and otherwise generates
one child per action, in increasing order of the actions. It keeps, for every state reached, the
least cost found so far: a child whose cost is not below the entry of its state is dropped, and any
other child lowers that entry, replaces the open node of its state, if any, and is open, also when
its state has been removed before. Then:

1. for every allowance of fewer than $2^m + 1$ removals, the search reports that it has spent its
   allowance with a nonempty frontier;
2. there is a plan of least cost from the start to the goal that the search returns, with its cost,
   for every allowance of at least $2^m + 1$ removals.

So the search removes exactly $2^m + 1$ nodes.

Source: in substance, an admissible heuristic with which the search that reopens nodes removes
exponentially many nodes is in A. Martelli, *On the complexity of admissible search algorithms*,
Artificial Intelligence 8 (1977); the search is the A\* algorithm of P. E. Hart, N. J. Nilsson and
B. Raphael, *A formal basis for the heuristic determination of minimum cost paths*, IEEE
Transactions on Systems Science and Cybernetics 4 (1968), in its graph form. Derived here: this
family, its heuristic and the number of removals. -/
theorem bestFirst_reopen (m : ℕ) (hm : 1 ≤ m) :
    (∀ fuel < 2 ^ m + 1,
      bestFirst (reopenFamily m) (fun s _ g => g + reopenHeuristic m s) (.graph true) fuel =
        .exhausted) ∧
    ∃ sol : (reopenFamily m).Solution (reopenFamily m).initial,
      (sol.1.cost : ℝ≥0∞) = (reopenFamily m).optimalCost (reopenFamily m).initial ∧
      ∀ fuel ≥ 2 ^ m + 1,
        bestFirst (reopenFamily m) (fun s _ g => g + reopenHeuristic m s) (.graph true) fuel =
          .success sol.1 sol.1.cost := by
  have hB : BaseC m (m + 1) 0
      (Function.update (fun _ => none) (reopenFamily m).initial (some 0),
        Function.update (fun _ => none) (reopenFamily m).initial (some (0, false))) := by
    intro u
    have hinit : ((reopenFamily m).initial : Fin (m + 2)).1 = m + 1 := rfl
    refine ⟨fun hu1 hu2 => ?_, fun hu0 => Or.inl ?_, fun hu => by omega⟩
    · have hne : u ≠ (reopenFamily m).initial := fun h => by rw [h, hinit] at hu2; omega
      dsimp only
      exact ⟨Function.update_of_ne hne _ _, Or.inl (Function.update_of_ne hne _ _)⟩
    · have hne : u ≠ (reopenFamily m).initial := fun h => by rw [h, hinit] at hu0; omega
      dsimp only
      exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have h₁ := expand_mid m (q := m + 1) (y := 0) (by omega) le_rfl hB
  obtain ⟨X', hR, hM⟩ := chain m (by omega) le_rfl
    (fun l hl1 hli => processes m hm l hl1 (by omega)) hB h₁ m (by omega)
  rw [Nat.cast_zero] at hR
  have ht := (hM 0).2.2.2.2.1 rfl hm
  obtain ⟨hex, sol, hc, hsucc⟩ := family_result m true (fun s _ g => g + reopenHeuristic m s)
    (reopenHeuristic m) (fun _ _ _ => rfl) (reach_first m true _ hR) ht.1
    (fun u c hu hne => by
      have hu1 : 1 ≤ u.1 := Nat.one_le_iff_ne_zero.2 (fun h => hne (Fin.ext h))
      rcases Nat.lt_or_ge m u.1 with hum | hum
      · rw [((hM u).1 (by omega)).1] at hu
        exact (Option.some_ne_none c hu.symm).elim
      · rw [((hM u).2.2.1 hu1 hum).1] at hu
        exact (Option.some_ne_none c hu.symm).elim)
  have hN : 2 ^ m - 1 + 1 + 1 = 2 ^ m + 1 := by
    have : 0 < 2 ^ m := by positivity
    omega
  rw [hN] at hex hsucc
  refine ⟨hex, sol, ?_, hsucc⟩
  rw [hc, (reopenFamily_facts m).2.2.2]
  have e : 0 + cDown (m + 1) m + m - 1 + bGoal m = 2 ^ (m + 1) + 2 * m + 1 := by
    unfold cDown bGoal
    rw [Nat.sub_self, zero_add, show m + 1 - m = 1 by omega]
    omega
  rw [e]
  rfl

/-- **On the family, A\* graph search without reopening, with the heuristic above and ties broken by
earliest insertion, removes exactly $m + 2$ nodes and returns a plan of cost $2^{m+2} + 2m - 3$, for
every $m \ge 1$.** Let $m \ge 1$ and run best-first graph search without reopening on the family of
states $0, \dots, m + 1$, with the score $g + h(k)$ for a node of cost $g$ so far at state $k$,
where $h$ is the heuristic above. At each step the search removes an open node of least score, the
earliest inserted among those; it returns the node's plan if its state is the goal, and otherwise
generates one child per action, in increasing order of the actions. It keeps, for every state
reached, the least cost found so far: a child whose cost is not below the entry of its state is
dropped; any other child lowers that entry, and, unless its state has been removed before, replaces
the open node of its state, if any, and is open. Then:

1. for every allowance of fewer than $m + 2$ removals, the search reports that it has spent its
   allowance with a nonempty frontier;
2. there is a plan from the start to the goal of cost $2^{m+2} + 2m - 3$, where the subtraction is
   of a smaller number, that the search returns, with its cost, for every allowance of at least
   $m + 2$ removals.

So the search removes exactly $m + 2$ nodes.

Source: the search is the A\* algorithm of P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis
for the heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and
Cybernetics 4 (1968), in a graph form that does not reopen states. Derived here: the number of
removals and the cost of the plan. -/
theorem bestFirst_noReopen (m : ℕ) (hm : 1 ≤ m) :
    (∀ fuel < m + 2,
      bestFirst (reopenFamily m) (fun s _ g => g + reopenHeuristic m s) (.graph false) fuel =
        .exhausted) ∧
    ∃ sol : (reopenFamily m).Solution (reopenFamily m).initial,
      sol.1.cost = ((2 ^ (m + 2) + 2 * m - 3 : ℕ) : ℝ≥0) ∧
      ∀ fuel ≥ m + 2,
        bestFirst (reopenFamily m) (fun s _ g => g + reopenHeuristic m s) (.graph false) fuel =
          .success sol.1 sol.1.cost := by
  obtain ⟨Y, hY, hYm⟩ := zb_run m hm m 0 (zero_add m) _ (zb_first m hm)
  have h0 := (hYm 0).2.2.2.2 rfl hm
  obtain ⟨hex, sol, hc, hsucc⟩ := family_result m false (fun s _ g => g + reopenHeuristic m s)
    (reopenHeuristic m) (fun _ _ _ => rfl) (reach_first m false _ hY) h0.1
    (fun u c hu hne => by
      have hu1 : 1 ≤ u.1 := Nat.one_le_iff_ne_zero.2 (fun h => hne (Fin.ext h))
      rcases Nat.lt_or_ge m u.1 with hum | hum
      · rw [((hYm u).1 (by omega)).1] at hu
        exact (Option.some_ne_none c hu.symm).elim
      · rw [((hYm u).2.2.1 hu1 hum).1] at hu
        exact (Option.some_ne_none c hu.symm).elim)
  exact ⟨hex, sol, hc, hsucc⟩

/-- **On the family, best-first graph search with the heuristic $0$, with or without reopening and
with ties broken by earliest insertion, removes exactly $m + 2$ nodes and returns a plan of least
cost, for every $m \ge 1$.** Let $m \ge 1$ and run best-first graph search on the family of states
$0, \dots, m + 1$, with reopening or without, with the score $g$ for a node of cost $g$ so far. At
each step the search removes an open node of least score, the earliest inserted among those; it
returns the node's plan if its state is the goal, and otherwise generates one child per action, in
increasing order of the actions. It keeps, for every state reached, the least cost found so far: a
child whose cost is not below the entry of its state is dropped; any other child lowers that entry
and replaces the open node of its state, if any. With reopening this child is open; without
reopening it is open unless its state has been removed before. Then:

1. for every allowance of fewer than $m + 2$ removals, the search reports that it has spent its
   allowance with a nonempty frontier;
2. there is a plan of least cost from the start to the goal that the search returns, with its cost,
   for every allowance of at least $m + 2$ removals.

So the search removes exactly $m + 2$ nodes.

Source: the search is the A\* algorithm of P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis
for the heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and
Cybernetics 4 (1968), with the heuristic $0$, in its graph form. Derived here: the number of
removals. -/
theorem bestFirst_zeroHeuristic (m : ℕ) (hm : 1 ≤ m) (reopen : Bool) :
    (∀ fuel < m + 2,
      bestFirst (reopenFamily m) (fun _ _ g => g) (.graph reopen) fuel = .exhausted) ∧
    ∃ sol : (reopenFamily m).Solution (reopenFamily m).initial,
      (sol.1.cost : ℝ≥0∞) = (reopenFamily m).optimalCost (reopenFamily m).initial ∧
      ∀ fuel ≥ m + 2,
        bestFirst (reopenFamily m) (fun _ _ g => g) (.graph reopen) fuel =
          .success sol.1 sol.1.cost := by
  obtain ⟨Y, hY, hY1⟩ := zc_run m reopen (m + 1) (by omega) le_rfl _ (zc_first m hm reopen)
  rw [Nat.add_sub_cancel] at hY
  have h0 := (hY1 0).2.2.1 rfl rfl
  obtain ⟨hex, sol, hc, hsucc⟩ := family_result m reopen (fun _ _ g => g) (fun _ => 0)
    (fun _ _ _ => (add_zero _).symm) (reach_first m reopen _ hY) h0.1
    (fun u c hu hne => by
      have hu1 : 1 ≤ u.1 := Nat.one_le_iff_ne_zero.2 (fun h => hne (Fin.ext h))
      rw [((hY1 u).2.1 hu1).1] at hu
      exact (Option.some_ne_none c hu.symm).elim)
  refine ⟨hex, sol, ?_, hsucc⟩
  rw [hc, (reopenFamily_facts m).2.2.2]
  rfl

end Cslib.Planning.AStarReopening
