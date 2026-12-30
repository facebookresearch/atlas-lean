/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch
public import Mathlib.Order.Basic
public import Mathlib.Data.FinEnum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Ties in A\* tree search on the monotone grid from $(k, k)$ with the exact heuristic

Does the tie rule of A\* matter when the heuristic is exact? On the monotone grid, where a move
lowers one coordinate of a point of $\mathbb N^2$ by $1$ at cost $1$, start at $(k, k)$ and search
for the origin with the exact distance $x + y$ as heuristic. A\* tree search, which keeps no record
of the states it has reached and breaks ties between open nodes of least score by earliest
insertion, removes $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ nodes before it returns a shortest plan:
$520676$ for $k = 10$. Best-first tree search with the same score that breaks its ties toward the
node of larger cost so far, and then by earliest insertion, removes $2k + 1$ nodes before it
returns a shortest plan.

**Setting.** A move from $(x, y)$ leads to $(x - 1, y)$ or to $(x, y - 1)$, a coordinate $0$ staying
$0$, and costs $1$; the goal is the origin. Both searches are tree searches with insertion order
among nodes of equal score: at each step they remove an open node of least score, the earliest
inserted among those, return its plan if it ends at the origin, and otherwise append its two
children. For A\* the score of a node with cost $g$ so far, ending at $(x, y)$, is $g + x + y$; for
the second search it is the pair $(g + x + y, g)$ in lexicographic order, the second coordinate
ordered from large to small. A search removes exactly $R$ nodes when it reports that it has spent
its allowance with a nonempty frontier for every allowance of fewer than $R$ removals, and returns
a plan of least cost for every allowance of at least $R$ removals.

* `monotoneGrid`, `instFinEnumAction`: the monotone grid from $(k, k)$ as a deterministic search
  problem, and its two moves listed.
* `optimalCost_monotoneGrid`: for every $k$, the least cost from $(x, y)$ to the origin is $x + y$,
  so the heuristic $x + y$ is exact.
* `aStarTree_monotoneGrid`: for every $k \ge 0$, A\* tree search on the monotone grid from
  $(k, k)$ with heuristic $x + y$ and ties broken by insertion order removes exactly
  $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ nodes, and returns a plan of least cost.
* `bestFirst_deeper_monotoneGrid`: for every $k \ge 0$, best-first tree search on the monotone
  grid from $(k, k)$ with the lexicographic score $(g + x + y, g)$, larger $g$ first, and insertion
  order among equal scores removes exactly $2k + 1$ nodes, and returns a plan of least cost.

**Reading.** On the monotone grid from $(k, k)$ with the exact heuristic, A\* tree search with ties
broken by insertion order removes $4, 14, 50, 182, 672$ nodes for $k = 1, \dots, 5$, and $520676$
for $k = 10$, where a shortest plan costs $20$; breaking the ties toward the larger cost removes
$2k + 1$ nodes, $21$ for $k = 10$.

## References

* P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics 4 (1968).
* J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem Solving*,
  Addison-Wesley, 1984.
* M. Asai and A. Fukunaga, *Tiebreaking strategies for A\* search: how to explore the final
  frontier*, Proceedings of the AAAI Conference on Artificial Intelligence 30 (2016).
-/

@[expose] public section

open scoped NNReal ENNReal BigOperators

namespace Cslib.Planning.AStarTieBreaking

open Cslib.Planning.DeterministicSearch

/-- **The monotone grid from $(k, k)$.** For a natural number $k$, the deterministic search problem
whose states are the points of $\mathbb N^2$, whose start is $(k, k)$, whose two moves at a point
$(x, y)$ lead to $(x - 1, y)$ and to $(x, y - 1)$, a coordinate $0$ staying $0$, each at cost $1$,
and whose goal is the origin.

Source: introduced here, as notation. -/
def monotoneGrid (k : ℕ) : Problem (ℕ × ℕ) where
  initial := (k, k)
  Action _ := Fin 2
  step s a := if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)
  goal s := s = (0, 0)
  goalDecidable := inferInstance
  stepCost _ _ := 1

/-- **The two moves of the monotone grid, listed.** For natural numbers $k$ and a point $s$ of
$\mathbb N^2$, the listing of the two moves at $s$, first the move that lowers the first
coordinate, then the move that lowers the second.

Source: introduced here, as notation. -/
instance instFinEnumAction (k : ℕ) (s : ℕ × ℕ) : FinEnum ((monotoneGrid k).Action s) :=
  inferInstanceAs (FinEnum (Fin 2))

/-! ### Best-first tree search -/

section TreeSearch

open Cslib.Planning.DeterministicSearch.BestFirst

variable {State Score : Type*} {P : Problem State} [LinearOrder Score]

-- The children that expanding `n` appends, one per action in enumeration order.
private noncomputable def children [∀ s, FinEnum (P.Action s)] (n : Node P) : List (Node P) :=
  (FinEnum.toList (P.Action n.state)).map fun a =>
    ⟨P.step n.state a, fun tail => n.prefixPlan (.cons a tail), n.cost + P.stepCost n.state a⟩

-- The node's recorded prefix extends a suffix by the node's cost and keeps the suffix's endpoint.
private def WF (n : Node P) : Prop :=
  ∀ tail : P.Plan n.state,
    (n.prefixPlan tail).cost = n.cost + tail.cost ∧ (n.prefixPlan tail).endState = tail.endState

-- The root has the empty prefix and cost `0`.
private theorem wf_root : WF (⟨P.initial, id, 0⟩ : Node P) :=
  fun _ => ⟨by simp, rfl⟩

-- The children of a node with the recorded prefix property have it too.
private theorem wf_of_mem_children [∀ s, FinEnum (P.Action s)] {n c : Node P} (hn : WF n)
    (hc : c ∈ children n) : WF c := by
  simp only [children, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  intro tail
  obtain ⟨h1, h2⟩ := hn (.cons a tail)
  refine ⟨?_, h2⟩
  rw [h1]
  simp only [Problem.Plan.cost, add_assoc]

-- Enqueueing a list in tree mode appends it to the open nodes.
private theorem foldl_enqueue_tree_openNodes [DecidableEq State] (l : List (Node P))
    (F : Frontier P) : (l.foldl (Frontier.enqueue P .tree) F).openNodes = F.openNodes ++ l := by
  induction l generalizing F with
  | nil => simp
  | cons c l ih =>
    obtain ⟨nodes, reached⟩ := F
    rw [List.foldl_cons, ih, Frontier.enqueue_tree]
    simp

-- Expanding a node in tree mode appends its children to the open nodes.
private theorem expand_tree_openNodes [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (F : Frontier P) (n : Node P) :
    (Frontier.expand P .tree F n).openNodes = F.openNodes ++ children n := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨s, b, g⟩ := n
  rw [Frontier.expand_eq, foldl_enqueue_tree_openNodes]
  rfl

-- The score of a node as the search sees it.
private abbrev nodeScore (score : State → P.Plan P.initial → ℝ≥0 → Score) (n : Node P) : Score :=
  score n.state (n.prefixPlan (.nil n.state)) n.cost

-- The selection fails exactly on an empty list of open nodes.
private theorem select_eq_none_iff (score : State → P.Plan P.initial → ℝ≥0 → Score)
    (nodes : List (Node P)) : Frontier.select P score nodes = none ↔ nodes = [] := by
  rw [Frontier.select_eq, Option.map_eq_none_iff, List.min?_eq_none_iff, List.map_eq_nil_iff,
    List.zipIdx_eq_nil_iff]

-- The selected index holds a node of least score, and every earlier node has a larger score.
private theorem select_spec (score : State → P.Plan P.initial → ℝ≥0 → Score)
    {nodes : List (Node P)} {idx : ℕ} (hi : Frontier.select P score nodes = some idx) :
    ∃ n, nodes[idx]? = some n ∧ (∀ m ∈ nodes, nodeScore score n ≤ nodeScore score m) ∧
      ∀ j < idx, ∀ m, nodes[j]? = some m → nodeScore score n < nodeScore score m := by
  rw [Frontier.select_eq, Option.map_eq_some_iff] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  have hle : ∀ x ∈ (nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, idx) =>
      (toLex (score s (buildPlan (.nil s)) g, idx) : Score ×ₗ ℕ)), k ≤ x :=
    (List.le_min?_iff hk).1 (le_refl k)
  have hmem := List.min?_mem hk
  rw [List.mem_map] at hmem
  obtain ⟨⟨⟨s, b, g⟩, j⟩, hx, rfl⟩ := hmem
  refine ⟨⟨s, b, g⟩, List.mem_zipIdx_iff_getElem?.1 hx, fun m hm => ?_, fun j' hj' m hm => ?_⟩
  · obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hm
    have hm' : (m, j') ∈ nodes.zipIdx := List.mem_zipIdx_iff_getElem?.2 hj'
    have hkm := hle _ (List.mem_map_of_mem hm')
    obtain ⟨s', b', g'⟩ := m
    exact (Prod.Lex.toLex_le_toLex'.1 hkm).1
  · have hm' : (m, j') ∈ nodes.zipIdx := List.mem_zipIdx_iff_getElem?.2 hm
    have hkm := hle _ (List.mem_map_of_mem hm')
    obtain ⟨s', b', g'⟩ := m
    change j' < j at hj'
    rcases Prod.Lex.toLex_le_toLex.1 hkm with h | ⟨-, h⟩
    · exact h
    · exact absurd h (by simp only [not_le]; exact hj')

-- A step that selects a goal node returns its plan and cost.
private theorem advance_of_goal [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {idx : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some idx) (hm : nodes[idx]? = some m)
    (hgoal : P.goal m.state) :
    Frontier.advance P score .tree ⟨nodes, reached⟩ =
      .error (.success (m.prefixPlan (.nil m.state)) m.cost) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_left hgoal

-- A step that selects a node off the goal removes and expands it.
private theorem advance_of_not_goal [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (Node P)}
    (reached : List (State × ℝ≥0 × Bool)) {idx : ℕ} {m : Node P}
    (hi : Frontier.select P score nodes = some idx) (hm : nodes[idx]? = some m)
    (hgoal : ¬ P.goal m.state) :
    Frontier.advance P score .tree ⟨nodes, reached⟩ =
      .ok (Frontier.expand P .tree ⟨nodes.eraseIdx idx, reached⟩ m) := by
  obtain ⟨s, b, g⟩ := m
  rw [Frontier.advance_eq, hi]
  simp only [Option.bind_some, List.head?_drop, hm, Option.map_some]
  exact ite_eq_right hgoal

-- A run that continues for `T - 1` steps and then stops removes exactly `T` nodes.
private theorem run_of_steps [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (J : ℕ → Frontier P → Prop) (T : ℕ)
    (Good : Outcome P → Prop)
    (hstep : ∀ t F, t + 1 < T → J t F →
      ∃ F', Frontier.advance P score .tree F = .ok F' ∧ J (t + 1) F')
    (hne : ∀ t F, t < T → J t F → F.openNodes ≠ [])
    (hend : ∀ F, J (T - 1) F → ∃ O, Frontier.advance P score .tree F = .error O ∧ Good O) :
    ∀ m t F, J t F → t + m + 1 = T →
      (∀ fuel ≤ m, run P score .tree fuel F = .exhausted) ∧
        ∃ O, Good O ∧ ∀ fuel ≥ m + 1, run P score .tree fuel F = O := by
  have hzero : ∀ t F, t < T → J t F → run P score .tree 0 F = .exhausted := by
    intro t F ht hI
    obtain ⟨nodes, reached⟩ := F
    rw [run_zero]
    have h := hne t _ ht hI
    have h' : nodes.isEmpty = false := List.isEmpty_eq_false_iff.2 h
    simp [h']
  intro m
  induction m with
  | zero =>
    intro t F hI ht
    have hT : t = T - 1 := by omega
    rw [hT] at hI
    obtain ⟨O, hO, hgood⟩ := hend F hI
    rw [← hT] at hI
    refine ⟨fun fuel hfuel => ?_, O, hgood, fun fuel hfuel => ?_⟩
    · obtain rfl : fuel = 0 := by omega
      exact hzero t F (by omega) hI
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [run_succ, hO]
  | succ m ih =>
    intro t F hI ht
    obtain ⟨F', hF', hI'⟩ := hstep t F (by omega) hI
    obtain ⟨h1, O, hgood, h2⟩ := ih (t + 1) F' hI' (by omega)
    refine ⟨fun fuel hfuel => ?_, O, hgood, fun fuel hfuel => ?_⟩
    · rcases fuel with _ | f
      · exact hzero t F (by omega) hI
      · rw [run_succ, hF']
        exact h1 f (by omega)
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [run_succ, hF']
      exact h2 f (by omega)

end TreeSearch

-- A list filtered by a test that the entry at index `i` passes and every earlier entry fails.
private theorem filter_eq_cons_eraseIdx {α : Type*} (p : α → Bool) {l : List α} {idx : ℕ} {m : α}
    (hm : l[idx]? = some m) (hpm : p m = true)
    (hlt : ∀ j < idx, ∀ x, l[j]? = some x → p x = false) :
    l.filter p = m :: (l.eraseIdx idx).filter p := by
  induction l generalizing idx with
  | nil => simp at hm
  | cons a l ih =>
    rcases idx with _ | idx
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp [hpm]
    · have ha : p a = false := hlt 0 (by omega) a rfl
      rw [List.eraseIdx_cons_succ, List.filter_cons_of_neg (by simp [ha]),
        List.filter_cons_of_neg (by simp [ha])]
      exact ih hm fun j hj x hx => hlt (j + 1) (by omega) x hx

/-! ### The queue of the nodes of least score -/

-- The points one useful move away, first the one with a smaller first coordinate.
private def kids (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  (if 0 < s.1 then [(s.1 - 1, s.2)] else []) ++ (if 0 < s.2 then [(s.1, s.2 - 1)] else [])

-- One step of the queue: remove the first point and append the points one useful move away.
private def bfs : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | q :: Q => Q ++ kids q

-- The ends of the monotone plans of `d` useful moves from `s`, in the order of the queue.
private def lvl (s : ℕ × ℕ) (d : ℕ) : List (ℕ × ℕ) := (fun L => L.flatMap kids)^[d] [s]

-- The plans of `d + 1` useful moves extend those of `d` moves by one move.
private theorem lvl_succ (s : ℕ × ℕ) (d : ℕ) : lvl s (d + 1) = (lvl s d).flatMap kids :=
  Function.iterate_succ_apply' _ _ _

-- The plans of `d + 1` useful moves start with one move and go on with `d` moves.
private theorem lvl_succ' (s : ℕ × ℕ) (d : ℕ) :
    lvl s (d + 1) = (kids s).flatMap fun c => lvl c d := by
  induction d with
  | zero => simp [lvl]
  | succ d ih =>
    rw [lvl_succ, ih, List.flatMap_assoc]
    simp only [lvl_succ]

-- Every useful move lowers the sum of the coordinates by one.
private theorem mem_kids {s c : ℕ × ℕ} (hc : c ∈ kids s) : c.1 + c.2 + 1 = s.1 + s.2 := by
  simp only [kids, List.mem_append] at hc
  rcases hc with hc | hc <;> split_ifs at hc with h
  · rw [List.mem_singleton] at hc
    subst hc
    change s.1 - 1 + s.2 + 1 = s.1 + s.2
    omega
  · exact absurd hc List.not_mem_nil
  · rw [List.mem_singleton] at hc
    subst hc
    change s.1 + (s.2 - 1) + 1 = s.1 + s.2
    omega
  · exact absurd hc List.not_mem_nil

-- The end of a plan of `d` useful moves has its coordinates summing to `d` fewer.
private theorem mem_lvl {s c : ℕ × ℕ} {d : ℕ} (hc : c ∈ lvl s d) : c.1 + c.2 + d = s.1 + s.2 := by
  induction d generalizing c with
  | zero =>
    change c ∈ [s] at hc
    rw [List.mem_singleton] at hc
    subst hc
    rfl
  | succ d ih =>
    rw [lvl_succ, List.mem_flatMap] at hc
    obtain ⟨b, hb, hcb⟩ := hc
    have h1 := ih hb
    have h2 := mem_kids hcb
    omega

-- The number of plans of `d` useful moves from `s`.
private theorem length_lvl_succ (x y d : ℕ) :
    (lvl (x, y) (d + 1)).length =
      (if 0 < x then (lvl (x - 1, y) d).length else 0) +
        (if 0 < y then (lvl (x, y - 1) d).length else 0) := by
  rw [lvl_succ', List.length_flatMap]
  simp only [kids]
  split_ifs <;> simp

-- The number of plans of at most `x + y` useful moves from `(x, y)`, plus one.
private theorem sum_length_lvl (n : ℕ) : ∀ x y, x + y = n →
    ∑ d ∈ Finset.range (n + 1), (lvl (x, y) d).length + 1 = Nat.choose (n + 2) (x + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hxy
    rw [Finset.sum_range_succ']
    simp only [length_lvl_succ, Finset.sum_add_distrib]
    have h0 : (lvl (x, y) 0).length = 1 := rfl
    rw [h0]
    rcases Nat.eq_zero_or_pos x with hx | hx <;> rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hx hy
      subst hxy
      simp
    · subst hx
      simp only [lt_irrefl, ↓reduceIte, hy, Finset.sum_const_zero, zero_add]
      have h := ih (n - 1) (by omega) 0 (y - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
      simp only [zero_add, Nat.choose_one_right] at h ⊢
      omega
    · subst hy
      simp only [lt_irrefl, ↓reduceIte, hx, Finset.sum_const_zero, add_zero]
      have h := ih (n - 1) (by omega) (x - 1) 0 (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
        show x - 1 + 1 = x by omega] at h
      have hc : Nat.choose (n + 1) x = n + 1 := by
        rw [show x = n by omega, Nat.choose_succ_self_right]
      have hc' : Nat.choose (n + 2) (x + 1) = n + 2 := by
        rw [show x = n by omega, show n + 2 = (n + 1) + 1 by ring, Nat.choose_succ_self_right]
      omega
    · simp only [hx, hy, ↓reduceIte]
      have h1 := ih (n - 1) (by omega) (x - 1) y (by omega)
      have h2 := ih (n - 1) (by omega) x (y - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
        show x - 1 + 1 = x by omega] at h1
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h2
      have hp : Nat.choose (n + 2) (x + 1) = Nat.choose (n + 1) x + Nat.choose (n + 1) (x + 1) :=
        Nat.choose_succ_succ (n + 1) x
      omega

-- The number of plans of `x + y` useful moves from `(x, y)`.
private theorem length_lvl_top (n : ℕ) : ∀ x y, x + y = n →
    (lvl (x, y) n).length = Nat.choose n x := by
  induction n with
  | zero =>
    intro x y hxy
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rfl
  | succ n ih =>
    intro x y hxy
    rw [length_lvl_succ]
    rcases Nat.eq_zero_or_pos x with hx | hx <;> rcases Nat.eq_zero_or_pos y with hy | hy
    · omega
    · subst hx
      simp only [lt_irrefl, ↓reduceIte, hy, zero_add, Nat.choose_zero_right]
      rw [ih 0 (y - 1) (by omega), Nat.choose_zero_right]
    · subst hy
      simp only [lt_irrefl, ↓reduceIte, hx, add_zero]
      rw [ih (x - 1) 0 (by omega), show x = n + 1 by omega, Nat.choose_self,
        show n + 1 - 1 = n by omega, Nat.choose_self]
    · simp only [hx, hy, ↓reduceIte]
      rw [ih (x - 1) y (by omega), ih x (y - 1) (by omega)]
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      rw [Nat.choose_succ_succ, show x' + 1 - 1 = x' by omega]

-- The queue after `r` steps from a list of points.
private theorem bfs_iterate (A B : List (ℕ × ℕ)) :
    ∀ r ≤ A.length, bfs^[r] (A ++ B) = A.drop r ++ B ++ (A.take r).flatMap kids := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply', ih (by omega), List.drop_eq_getElem_cons (by omega)]
    simp only [List.cons_append, bfs, List.take_add_one,
      List.getElem?_eq_getElem (show r < A.length by omega),
      Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

-- The queue after all the plans of fewer than `d` useful moves.
private theorem bfs_iterate_levels (s : ℕ × ℕ) (d : ℕ) :
    bfs^[∑ e ∈ Finset.range d, (lvl s e).length] [s] = lvl s d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Finset.sum_range_succ, add_comm, Function.iterate_add_apply, ih]
    have h := bfs_iterate (lvl s d) [] (lvl s d).length le_rfl
    simp only [List.append_nil, List.drop_length, List.nil_append, List.take_length] at h
    rw [h, lvl_succ]

-- Before all the plans of `2k` useful moves, the first point of the queue is not the origin.
private theorem bfs_head_ne (k : ℕ) :
    ∀ d ≤ 2 * k, ∀ t < ∑ e ∈ Finset.range d, (lvl (k, k) e).length,
    ∃ q Q, bfs^[t] [(k, k)] = q :: Q ∧ q ≠ (0, 0) := by
  intro d
  induction d with
  | zero => intro _ t ht; simp at ht
  | succ d ih =>
    intro hd t ht
    rw [Finset.sum_range_succ] at ht
    by_cases htd : t < ∑ e ∈ Finset.range d, (lvl (k, k) e).length
    · exact ih (by omega) t htd
    · obtain ⟨r, rfl⟩ : ∃ r, t = (∑ e ∈ Finset.range d, (lvl (k, k) e).length) + r :=
        ⟨t - ∑ e ∈ Finset.range d, (lvl (k, k) e).length, by omega⟩
      have hr : r < (lvl (k, k) d).length := by omega
      rw [add_comm, Function.iterate_add_apply, bfs_iterate_levels]
      have h := bfs_iterate (lvl (k, k) d) [] r hr.le
      rw [List.append_nil] at h
      rw [h, List.drop_eq_getElem_cons hr]
      refine ⟨_, _, rfl, fun h0 => ?_⟩
      have hm := mem_lvl (List.getElem_mem hr)
      rw [h0] at hm
      simp at hm
      omega

-- After all the plans of fewer than `2k` useful moves, the queue starts with the origin.
private theorem bfs_head_eq (k : ℕ) :
    ∃ Q, bfs^[∑ e ∈ Finset.range (2 * k), (lvl (k, k) e).length] [(k, k)] = (0, 0) :: Q := by
  rw [bfs_iterate_levels]
  have hlen : 0 < (lvl (k, k) (2 * k)).length := by
    rw [length_lvl_top (2 * k) k k (by ring)]
    exact Nat.choose_pos (by omega)
  obtain ⟨c, Q, hcQ⟩ := List.exists_cons_of_length_pos hlen
  refine ⟨Q, ?_⟩
  rw [hcQ]
  have hm := mem_lvl (show c ∈ lvl (k, k) (2 * k) by rw [hcQ]; simp)
  have : c = (0, 0) := Prod.ext (by simp; omega) (by simp; omega)
  rw [this]

-- The number of points removed from the queue before the origin comes first.
private theorem sum_length_lvl_add_one (k : ℕ) :
    ∑ e ∈ Finset.range (2 * k), (lvl (k, k) e).length + 1 =
      Nat.choose (2 * k + 2) (k + 1) - Nat.choose (2 * k) k := by
  have h1 := sum_length_lvl (2 * k) k k (by ring)
  have h2 := length_lvl_top (2 * k) k k (by ring)
  rw [Finset.sum_range_succ, h2] at h1
  omega

/-! ### The grid -/

-- A move lowers the sum of the coordinates by at most one.
private theorem sum_le_step_add_one (k : ℕ) (s : ℕ × ℕ) (a : Fin 2) :
    s.1 + s.2 ≤ ((monotoneGrid k).step s a).1 + ((monotoneGrid k).step s a).2 + 1 := by
  change s.1 + s.2 ≤ (if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)).1 +
    (if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)).2 + 1
  split_ifs <;> simp <;> omega

-- Every plan to the origin costs at least the sum of the coordinates of its start.
private theorem sum_le_cost (k : ℕ) {s : ℕ × ℕ} (p : (monotoneGrid k).Plan s)
    (hp : p.endState = (0, 0)) : ((s.1 + s.2 : ℕ) : ℝ≥0) ≤ p.cost := by
  induction p with
  | nil s =>
    change s = (0, 0) at hp
    subst hp
    simp
  | cons a tail ih =>
    rename_i s
    have h := ih hp
    have hle := sum_le_step_add_one k s a
    change ((s.1 + s.2 : ℕ) : ℝ≥0) ≤ 1 + tail.cost
    calc ((s.1 + s.2 : ℕ) : ℝ≥0)
        ≤ ((((monotoneGrid k).step s a).1 + ((monotoneGrid k).step s a).2 + 1 : ℕ) : ℝ≥0) := by
          exact_mod_cast hle
      _ = 1 + ((((monotoneGrid k).step s a).1 + ((monotoneGrid k).step s a).2 : ℕ) : ℝ≥0) := by
          push_cast; ring
      _ ≤ 1 + tail.cost := add_le_add le_rfl h

-- A plan of useful moves to the origin.
private theorem exists_plan (k n : ℕ) : ∀ s : ℕ × ℕ, s.1 + s.2 = n →
    ∃ p : (monotoneGrid k).Plan s, p.endState = (0, 0) ∧ p.cost = n := by
  induction n with
  | zero =>
    intro s hs
    have h : s = (0, 0) := Prod.ext (by simp; omega) (by simp; omega)
    subst h
    exact ⟨.nil _, rfl, by simp [Problem.Plan.cost]⟩
  | succ n ih =>
    intro s hs
    obtain ⟨a, ha⟩ : ∃ a : Fin 2,
        ((monotoneGrid k).step s a).1 + ((monotoneGrid k).step s a).2 = n := by
      by_cases h1 : 0 < s.1
      · exact ⟨0, by change (s.1 - 1) + s.2 = n; omega⟩
      · exact ⟨1, by change s.1 + (s.2 - 1) = n; omega⟩
    obtain ⟨q, hq, hc⟩ := ih _ ha
    refine ⟨.cons a q, hq, ?_⟩
    change 1 + q.cost = _
    rw [hc]
    push_cast
    ring

/-- **On the monotone grid from $(k, k)$, the least cost from $(x, y)$ to the origin is $x + y$.**
For all natural numbers $k$, $x$ and $y$, the least cost of a plan from $(x, y)$ to the origin in
the monotone grid from $(k, k)$, where every move lowers one coordinate by $1$, a coordinate $0$
staying $0$, at cost $1$, is $x + y$.

Source: derived here. -/
theorem optimalCost_monotoneGrid (k x y : ℕ) :
    (monotoneGrid k).optimalCost (x, y) = ((x + y : ℕ) : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf fun p => ?_)
  · obtain ⟨p, hp, hc⟩ := exists_plan k (x + y) (x, y) rfl
    calc _ ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hp⟩
      _ = _ := by rw [hc]; push_cast; rfl
  · have h := sum_le_cost k p.1 p.2
    have h' : (((x + y : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ (p.1.cost : ℝ≥0∞) := ENNReal.coe_le_coe.2 h
    simpa using h'

-- The children of a node of the grid.
private theorem children_monotoneGrid (k : ℕ) (n : BestFirst.Node (monotoneGrid k)) :
    children n = [⟨(monotoneGrid k).step n.state (0 : Fin 2),
        fun tail => n.prefixPlan (.cons (0 : Fin 2) tail), n.cost + 1⟩,
      ⟨(monotoneGrid k).step n.state (1 : Fin 2),
        fun tail => n.prefixPlan (.cons (1 : Fin 2) tail), n.cost + 1⟩] := rfl

-- The score of the children of a node.
private theorem child_score (k : ℕ) (s : ℕ × ℕ) (g : ℝ≥0) (a : Fin 2) :
    (if (if a = 0 then 0 < s.1 else 0 < s.2) then
      g + 1 + ((((monotoneGrid k).step s a).1 + ((monotoneGrid k).step s a).2 : ℕ) : ℝ≥0) =
        g + ((s.1 + s.2 : ℕ) : ℝ≥0)
    else (monotoneGrid k).step s a = s) := by
  change (if (if a = 0 then 0 < s.1 else 0 < s.2) then
      g + 1 + (((if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)).1 +
        (if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)).2 : ℕ) : ℝ≥0) =
        g + ((s.1 + s.2 : ℕ) : ℝ≥0)
    else (if a = 0 then (s.1 - 1, s.2) else (s.1, s.2 - 1)) = s)
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    split_ifs with h
    · rw [add_assoc, ← Nat.cast_one (R := ℝ≥0), ← Nat.cast_add]
      congr 2
      omega
    · exact Prod.ext (by simp; omega) rfl
  · simp only [ha, ↓reduceIte]
    split_ifs with h
    · rw [add_assoc, ← Nat.cast_one (R := ℝ≥0), ← Nat.cast_add]
      congr 2
      omega
    · exact Prod.ext rfl (by simp; omega)

-- The test of the nodes of score `2k`, the least score.
private noncomputable def plateau (k : ℕ) (n : BestFirst.Node (monotoneGrid k)) : Bool :=
  decide (n.cost + ((n.state.1 + n.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0))

-- A child of a node of score `2k` has score `2k` exactly when its move is useful, and score
-- `2k + 1` otherwise.
private theorem plateau_child (k : ℕ) (n : BestFirst.Node (monotoneGrid k))
    (hn : n.cost + ((n.state.1 + n.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0)) (a : Fin 2)
    (f : (monotoneGrid k).Plan ((monotoneGrid k).step n.state a) →
      (monotoneGrid k).Plan (monotoneGrid k).initial) :
    (plateau k ⟨(monotoneGrid k).step n.state a, f, n.cost + 1⟩ = true ↔
        (if a = 0 then 0 < n.state.1 else 0 < n.state.2)) ∧
      ((2 * k : ℕ) : ℝ≥0) ≤ n.cost + 1 +
        ((((monotoneGrid k).step n.state a).1 + ((monotoneGrid k).step n.state a).2 : ℕ) :
          ℝ≥0) := by
  have h := child_score k n.state n.cost a
  have hne : ∀ x : ℝ≥0, x + 1 ≠ x := fun x hx => by
    have : (x : ℝ) + 1 = x := by exact_mod_cast hx
    linarith
  simp only [plateau, decide_eq_true_eq]
  by_cases hu : (if a = 0 then 0 < n.state.1 else 0 < n.state.2)
  · rw [ite_eq_left hu] at h
    exact ⟨⟨fun _ => hu, fun _ => h.trans hn⟩, le_of_eq (hn.symm.trans h.symm)⟩
  · rw [ite_eq_right hu] at h
    rw [h]
    refine ⟨⟨fun h' => ?_, fun h' => absurd h' hu⟩, ?_⟩
    · exact absurd (by rw [add_right_comm, h', ← hn]) (hne _)
    · rw [← hn, add_right_comm]
      exact le_self_add

-- The children of a node of score `2k`: those of score `2k` end at the points one useful move
-- away, and the others have a larger score.
private theorem children_plateau (k : ℕ) (n : BestFirst.Node (monotoneGrid k))
    (hn : n.cost + ((n.state.1 + n.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0)) :
    ((children n).filter (plateau k)).map BestFirst.Node.state = kids n.state ∧
      (∀ c ∈ children n, c.cost = n.cost + 1) ∧
      ∀ c ∈ children n, ((2 * k : ℕ) : ℝ≥0) ≤ c.cost + ((c.state.1 + c.state.2 : ℕ) : ℝ≥0) := by
  obtain ⟨p0, q0⟩ := plateau_child k n hn 0 fun tail => n.prefixPlan (.cons (0 : Fin 2) tail)
  obtain ⟨p1, q1⟩ := plateau_child k n hn 1 fun tail => n.prefixPlan (.cons (1 : Fin 2) tail)
  simp only [Fin.isValue, ↓reduceIte] at p0 p1
  have hs0 : (monotoneGrid k).step n.state (0 : Fin 2) = (n.state.1 - 1, n.state.2) := rfl
  have hs1 : (monotoneGrid k).step n.state (1 : Fin 2) = (n.state.1, n.state.2 - 1) := rfl
  rw [children_monotoneGrid]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.filter_cons, List.filter_cons, List.filter_nil]
    by_cases ha : 0 < n.state.1 <;> by_cases hb : 0 < n.state.2
    · rw [ite_eq_left (p0.2 ha), ite_eq_left (p1.2 hb)]
      simp [kids, ha, hb, hs0, hs1]
    · rw [ite_eq_left (p0.2 ha), ite_eq_right (mt p1.1 hb)]
      simp [kids, ha, hb, hs0]
    · rw [ite_eq_right (mt p0.1 ha), ite_eq_left (p1.2 hb)]
      simp [kids, ha, hb, hs1]
    · rw [ite_eq_right (mt p0.1 ha), ite_eq_right (mt p1.1 hb)]
      simp [kids, ha, hb]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact q0
    · exact q1

-- The frontiers of A*: every open node has score at least `2k`, and the ends of the open nodes
-- of score `2k`, in their order, form the queue `Q`.
private def AInv (k : ℕ) (F : BestFirst.Frontier (monotoneGrid k)) (Q : List (ℕ × ℕ)) : Prop :=
  (∀ n ∈ F.openNodes, ((2 * k : ℕ) : ℝ≥0) ≤ n.cost + ((n.state.1 + n.state.2 : ℕ) : ℝ≥0)) ∧
    (F.openNodes.filter (plateau k)).map BestFirst.Node.state = Q

-- One step of A* removes the first open node of score `2k` and appends its children.
private theorem aInv_step (k : ℕ) {F : BestFirst.Frontier (monotoneGrid k)} {q : ℕ × ℕ}
    {Q : List (ℕ × ℕ)} (hI : AInv k F (q :: Q)) :
    (q ≠ (0, 0) → ∃ F', BestFirst.Frontier.advance (monotoneGrid k)
        (fun s _ g => g + ((s.1 + s.2 : ℕ) : ℝ≥0)) .tree F = .ok F' ∧
          AInv k F' (Q ++ kids q)) ∧
      (q = (0, 0) → ∃ O, BestFirst.Frontier.advance (monotoneGrid k)
        (fun s _ g => g + ((s.1 + s.2 : ℕ) : ℝ≥0)) .tree F = .error O) := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨hlow, hQ⟩ := hI
  have hfne : nodes.filter (plateau k) ≠ [] := by
    intro h
    rw [h] at hQ
    simp at hQ
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hfne
  have hxn : x ∈ nodes := List.mem_of_mem_filter hx
  have hpx : x.cost + ((x.state.1 + x.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) := by
    simpa [plateau] using (List.mem_filter.1 hx).2
  obtain ⟨idx, hi⟩ := Option.ne_none_iff_exists'.1
    (mt (select_eq_none_iff (fun s _ g => g + ((s.1 + s.2 : ℕ) : ℝ≥0)) nodes).1
      (List.ne_nil_of_mem hxn))
  obtain ⟨m, hm, hmin, hearly⟩ := select_spec _ hi
  have hmn : m ∈ nodes := List.mem_of_getElem? hm
  have hpm : m.cost + ((m.state.1 + m.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) :=
    le_antisymm ((hmin x hxn).trans (le_of_eq hpx)) (hlow m hmn)
  have hfilter : nodes.filter (plateau k) = m :: (nodes.eraseIdx idx).filter (plateau k) := by
    refine filter_eq_cons_eraseIdx _ hm (by simpa [plateau] using hpm) fun j hj y hy => ?_
    have hlt := hearly j hj y hy
    simp only [plateau, decide_eq_false_iff_not]
    intro hy'
    exact absurd (hpm.trans hy'.symm) (ne_of_lt hlt)
  rw [hfilter, List.map_cons, List.cons.injEq] at hQ
  obtain ⟨hmq, hQ'⟩ := hQ
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have hgoal : ¬ (monotoneGrid k).goal m.state := fun h => hq (hmq ▸ h)
    refine ⟨_, advance_of_not_goal _ reached hi hm hgoal, fun n hn => ?_, ?_⟩
    · rw [expand_tree_openNodes] at hn
      rcases List.mem_append.1 hn with hn | hn
      · exact hlow n (List.mem_of_mem_eraseIdx hn)
      · exact (children_plateau k m hpm).2.2 n hn
    · rw [expand_tree_openNodes, List.filter_append, List.map_append, hQ',
        (children_plateau k m hpm).1, hmq]
  · have hgoal : (monotoneGrid k).goal m.state := hmq.trans hq
    exact ⟨_, advance_of_goal _ reached hi hm hgoal⟩

/-- **On the monotone grid from $(k, k)$, A\* tree search with the exact heuristic $x + y$ and ties
broken by insertion order removes exactly $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ nodes and returns
a plan of least cost.** Let $k$ be a
natural number, and run A\* tree search on the monotone grid from $(k, k)$, where every move lowers
one coordinate by $1$, a coordinate $0$ staying $0$, at cost $1$, with the heuristic $x + y$ at
$(x, y)$. The search keeps no record of the states it has reached, removes at each step an open
node of least score $g + x + y$, $g$ its cost so far, the earliest inserted among those, returns
its plan if it ends at the origin, and otherwise appends its two children. Let
$R = \binom{2k + 2}{k + 1} - \binom{2k}{k}$. Then:

1. for every allowance of fewer than $R$ removals, the search reports that it has spent its
   allowance with a nonempty frontier;
2. there is a plan of least cost from $(k, k)$ to the origin that the search returns, with its
   cost, for every allowance of at least $R$ removals.

So the search removes exactly $R$ nodes.

Source: the search is the A\* algorithm of P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis
for the heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and
Cybernetics 4 (1968), in its tree form; that it returns a plan of least cost is the optimality of
A\* under a heuristic that never exceeds the least cost to a goal, of the same work. Derived here:
the number of removals. -/
theorem aStarTree_monotoneGrid (k : ℕ) :
    (∀ fuel < Nat.choose (2 * k + 2) (k + 1) - Nat.choose (2 * k) k,
      aStarTree (monotoneGrid k) (fun s => ((s.1 + s.2 : ℕ) : ℝ≥0)) fuel = .exhausted) ∧
    ∃ sol : (monotoneGrid k).Solution (monotoneGrid k).initial,
      (sol.1.cost : ℝ≥0∞) = (monotoneGrid k).optimalCost (monotoneGrid k).initial ∧
      ∀ fuel ≥ Nat.choose (2 * k + 2) (k + 1) - Nat.choose (2 * k) k,
        aStarTree (monotoneGrid k) (fun s => ((s.1 + s.2 : ℕ) : ℝ≥0)) fuel =
          .success sol.1 sol.1.cost := by
  set S := ∑ e ∈ Finset.range (2 * k), (lvl (k, k) e).length with hS
  have hT : Nat.choose (2 * k + 2) (k + 1) - Nat.choose (2 * k) k = S + 1 :=
    (sum_length_lvl_add_one k).symm
  rw [hT]
  have hrun := run_of_steps (P := monotoneGrid k) (fun s _ g => g + ((s.1 + s.2 : ℕ) : ℝ≥0))
    (fun t F => AInv k F (bfs^[t] [(k, k)])) (S + 1) (fun _ => True)
    (fun t F ht hI => by
      obtain ⟨q, Q, hQ, hq⟩ := bfs_head_ne k (2 * k) le_rfl t (by omega)
      rw [hQ] at hI
      obtain ⟨F', hF', hI'⟩ := (aInv_step k hI).1 hq
      refine ⟨F', hF', ?_⟩
      rw [Function.iterate_succ_apply', hQ]
      exact hI')
    (fun t F ht hI hF => by
      have hQne : bfs^[t] [(k, k)] ≠ [] := by
        rcases Nat.lt_or_ge t S with htS | htS
        · obtain ⟨q, Q, hQ, -⟩ := bfs_head_ne k (2 * k) le_rfl t htS
          rw [hQ]
          simp
        · obtain ⟨Q, hQ⟩ := bfs_head_eq k
          rw [show t = S by omega, hQ]
          simp
      apply hQne
      rw [← hI.2, hF]
      rfl)
    (fun F hI => by
      obtain ⟨Q, hQ⟩ := bfs_head_eq k
      simp only [Nat.add_sub_cancel] at hI
      rw [hQ] at hI
      obtain ⟨O, hO⟩ := (aInv_step k hI).2 rfl
      exact ⟨O, hO, trivial⟩)
    S 0 (BestFirst.Frontier.initial (monotoneGrid k) .tree)
    ⟨fun n hn => by
      rw [BestFirst.Frontier.initial_tree] at hn
      simp only [List.mem_singleton] at hn
      subst hn
      change ((2 * k : ℕ) : ℝ≥0) ≤ 0 + ((k + k : ℕ) : ℝ≥0)
      rw [zero_add, two_mul], by
      rw [BestFirst.Frontier.initial_tree]
      change (List.filter (plateau k) [⟨(k, k), id, 0⟩]).map BestFirst.Node.state = [(k, k)]
      have : plateau k ⟨(k, k), id, 0⟩ = true := by
        simp only [plateau, decide_eq_true_eq]
        rw [zero_add, two_mul]
      simp [this]⟩
    (by omega)
  obtain ⟨hex, O, -, hO⟩ := hrun
  obtain ⟨⟨sol, hsol, N, hN⟩, -⟩ := aStarTree_optimal (monotoneGrid k) (ε := 1) one_pos
    (fun _ _ => le_rfl)
    ⟨(exists_plan k (2 * k) (k, k) (by ring)).choose,
      (exists_plan k (2 * k) (k, k) (by ring)).choose_spec.1⟩
    (fun s => ((s.1 + s.2 : ℕ) : ℝ≥0))
    (fun s => by
      rw [show s = (s.1, s.2) from rfl, optimalCost_monotoneGrid]
      simp)
  have hOsol : O = .success sol.1 sol.1.cost := by
    rw [← hO (max (S + 1) N) (le_max_left _ _)]
    exact hN _ (le_max_right _ _)
  refine ⟨fun fuel hfuel => hex fuel (by omega), sol, hsol, fun fuel hfuel => ?_⟩
  change BestFirst.run _ _ _ fuel _ = _
  rw [hO fuel (by omega), hOsol]

-- The key of a node in the order that breaks ties toward the larger cost.
private abbrev deepKey (k : ℕ) (n : BestFirst.Node (monotoneGrid k)) : ℝ≥0 ×ₗ ℝ≥0ᵒᵈ :=
  toLex (n.cost + ((n.state.1 + n.state.2 : ℕ) : ℝ≥0), OrderDual.toDual n.cost)

-- The frontiers of the search that breaks ties toward the larger cost, after `t` removals.
private def DInv (k t : ℕ) (F : BestFirst.Frontier (monotoneGrid k)) : Prop :=
  (∀ n ∈ F.openNodes, WF n) ∧
    (∀ n ∈ F.openNodes,
      toLex (((2 * k : ℕ) : ℝ≥0), OrderDual.toDual ((t : ℕ) : ℝ≥0)) ≤ deepKey k n) ∧
    ∃ n ∈ F.openNodes, deepKey k n = toLex (((2 * k : ℕ) : ℝ≥0), OrderDual.toDual ((t : ℕ) : ℝ≥0))

-- The node that the search selects from such a frontier: cost `t` and score `2k`.
private theorem dInv_select (k t : ℕ) {nodes : List (BestFirst.Node (monotoneGrid k))}
    {reached : List ((ℕ × ℕ) × ℝ≥0 × Bool)} (hI : DInv k t ⟨nodes, reached⟩) :
    ∃ idx m, BestFirst.Frontier.select (monotoneGrid k)
        (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g)) nodes = some idx ∧
      nodes[idx]? = some m ∧ m.cost = t ∧ m.state.1 + m.state.2 + t = 2 * k := by
  obtain ⟨-, hlow, x, hx, hkx⟩ := hI
  obtain ⟨idx, hi⟩ := Option.ne_none_iff_exists'.1
    (mt (select_eq_none_iff (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0),
      OrderDual.toDual g)) nodes).1 (List.ne_nil_of_mem hx))
  obtain ⟨m, hm, hmin, -⟩ := select_spec _ hi
  have hmn : m ∈ nodes := List.mem_of_getElem? hm
  have hkm : deepKey k m = toLex (((2 * k : ℕ) : ℝ≥0), OrderDual.toDual ((t : ℕ) : ℝ≥0)) :=
    le_antisymm ((hmin x hx).trans (le_of_eq hkx)) (hlow m hmn)
  have h1 : m.cost + ((m.state.1 + m.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) :=
    congrArg (fun p => (ofLex p).1) hkm
  have h2 : m.cost = ((t : ℕ) : ℝ≥0) :=
    OrderDual.toDual.injective (congrArg (fun p => (ofLex p).2) hkm)
  refine ⟨idx, m, hi, hm, h2, ?_⟩
  rw [h2, ← Nat.cast_add] at h1
  have := Nat.cast_injective h1
  omega

-- One step of the search that breaks ties toward the larger cost.
private theorem dInv_step (k t : ℕ) (ht : t < 2 * k) {F : BestFirst.Frontier (monotoneGrid k)}
    (hI : DInv k t F) :
    ∃ F', BestFirst.Frontier.advance (monotoneGrid k)
        (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g)) .tree F = .ok F' ∧
      DInv k (t + 1) F' := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨idx, m, hi, hm, hcost, hsum⟩ := dInv_select k t hI
  obtain ⟨hwf, hlow, -⟩ := hI
  have hmn : m ∈ nodes := List.mem_of_getElem? hm
  have hpm : m.cost + ((m.state.1 + m.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) := by
    rw [hcost, ← Nat.cast_add]
    congr 1
    omega
  have hgoal : ¬ (monotoneGrid k).goal m.state := by
    intro h
    change m.state = (0, 0) at h
    rw [h] at hsum
    simp at hsum
    omega
  obtain ⟨hkids, hccost, hclow⟩ := children_plateau k m hpm
  have hstep : toLex (((2 * k : ℕ) : ℝ≥0), OrderDual.toDual (((t + 1 : ℕ) : ℕ) : ℝ≥0)) ≤
      toLex (((2 * k : ℕ) : ℝ≥0), OrderDual.toDual ((t : ℕ) : ℝ≥0)) := by
    rw [Prod.Lex.toLex_le_toLex]
    right
    refine ⟨rfl, ?_⟩
    rw [OrderDual.toDual_le_toDual]
    exact_mod_cast Nat.le_succ t
  refine ⟨_, advance_of_not_goal _ reached hi hm hgoal, ?_, ?_, ?_⟩
  · intro n hn
    rw [expand_tree_openNodes] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact hwf n (List.mem_of_mem_eraseIdx hn)
    · exact wf_of_mem_children (hwf m hmn) hn
  · intro n hn
    rw [expand_tree_openNodes] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact hstep.trans (hlow n (List.mem_of_mem_eraseIdx hn))
    · have hc := hccost n hn
      rcases (hclow n hn).lt_or_eq with hlt | heq
      · exact le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt))
      · rw [Prod.Lex.toLex_le_toLex]
        right
        refine ⟨heq, ?_⟩
        rw [hc, hcost]
        push_cast
        exact le_rfl
  · have hkne : kids m.state ≠ [] := by
      have : 0 < m.state.1 ∨ 0 < m.state.2 := by omega
      rcases this with h | h <;> simp [kids, h]
    rw [← hkids] at hkne
    have hfne : (children m).filter (plateau k) ≠ [] := fun h => hkne (by rw [h]; rfl)
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hfne
    have hcm : c ∈ children m := List.mem_of_mem_filter hc
    have hpc : c.cost + ((c.state.1 + c.state.2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) := by
      simpa [plateau] using (List.mem_filter.1 hc).2
    refine ⟨c, ?_, ?_⟩
    · rw [expand_tree_openNodes]
      exact List.mem_append_right _ hcm
    · rw [deepKey, hpc, hccost c hcm, hcost]
      push_cast
      rfl

/-- **On the monotone grid from $(k, k)$, best-first tree search with the score $g + x + y$, ties
broken toward the larger cost $g$ and then by insertion order, removes exactly $2k + 1$ nodes and
returns a plan of least cost.** Let $k$ be a natural number, and run best-first tree search on
the monotone grid from $(k, k)$, where every move lowers one coordinate by $1$, a coordinate $0$
staying $0$, at cost $1$, with the score $(g + x + y, g)$ of a node of cost $g$ so far ending at
$(x, y)$, in lexicographic order with the second coordinate ordered from large to small. The search
keeps no record of the states it has reached, removes at each step an open node of least score, the
earliest inserted among those, returns its plan if it ends at the origin, and otherwise appends its
two children. Then:

1. for every allowance of fewer than $2k + 1$ removals, the search reports that it has spent its
   allowance with a nonempty frontier;
2. there is a plan of least cost from $(k, k)$ to the origin that the search returns, with its
   cost, for every allowance of at least $2k + 1$ removals.

So the search removes exactly $2k + 1$ nodes.

Source: derived here. Breaking the ties of A\* toward the larger cost so far is discussed in
M. Asai and A. Fukunaga, *Tiebreaking strategies for A\* search: how to explore the final
frontier*, Proceedings of the AAAI Conference on Artificial Intelligence 30 (2016). -/
theorem bestFirst_deeper_monotoneGrid (k : ℕ) :
    (∀ fuel < 2 * k + 1,
      bestFirst (monotoneGrid k)
        (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g)) .tree fuel =
          .exhausted) ∧
    ∃ sol : (monotoneGrid k).Solution (monotoneGrid k).initial,
      (sol.1.cost : ℝ≥0∞) = (monotoneGrid k).optimalCost (monotoneGrid k).initial ∧
      ∀ fuel ≥ 2 * k + 1,
        bestFirst (monotoneGrid k)
          (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g)) .tree fuel =
            .success sol.1 sol.1.cost := by
  have hopt : (monotoneGrid k).optimalCost (monotoneGrid k).initial = ((2 * k : ℕ) : ℝ≥0∞) := by
    rw [show (monotoneGrid k).initial = (k, k) from rfl, optimalCost_monotoneGrid, two_mul]
  have hrun := run_of_steps (P := monotoneGrid k)
    (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g))
    (fun t F => DInv k t F) (2 * k + 1)
    (fun O => ∃ sol : (monotoneGrid k).Solution (monotoneGrid k).initial,
      (sol.1.cost : ℝ≥0∞) = (monotoneGrid k).optimalCost (monotoneGrid k).initial ∧
        O = .success sol.1 sol.1.cost)
    (fun t F ht hI => dInv_step k t (by omega) hI)
    (fun t F ht hI hF => by
      obtain ⟨-, -, x, hx, -⟩ := hI
      rw [hF] at hx
      simp at hx)
    (fun F hI => by
      obtain ⟨nodes, reached⟩ := F
      simp only [Nat.add_sub_cancel] at hI
      obtain ⟨idx, m, hi, hm, hcost, hsum⟩ := dInv_select k (2 * k) hI
      have hs : m.state = (0, 0) := Prod.ext (by simp; omega) (by simp; omega)
      have hw := hI.1 m (List.mem_of_getElem? hm) (.nil m.state)
      refine ⟨_, advance_of_goal _ reached hi hm hs, ⟨m.prefixPlan (.nil m.state), ?_⟩, ?_, ?_⟩
      · rw [hw.2]
        exact hs
      · change ((m.prefixPlan (.nil m.state)).cost : ℝ≥0∞) = _
        rw [hw.1, hopt, hcost]
        simp [Problem.Plan.cost]
      · have hc : (m.prefixPlan (.nil m.state)).cost = m.cost := by
          rw [hw.1]
          simp [Problem.Plan.cost]
        exact congrArg (BestFirst.Outcome.success (m.prefixPlan (.nil m.state))) hc.symm)
    (2 * k) 0 (BestFirst.Frontier.initial (monotoneGrid k) .tree)
    ⟨fun n hn => by
      rw [BestFirst.Frontier.initial_tree] at hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact wf_root,
    fun n hn => by
      rw [BestFirst.Frontier.initial_tree] at hn
      simp only [List.mem_singleton] at hn
      subst hn
      change _ ≤ toLex (0 + ((k + k : ℕ) : ℝ≥0), OrderDual.toDual (0 : ℝ≥0))
      rw [zero_add, ← two_mul]
      simp,
    ⟨⟨(monotoneGrid k).initial, id, 0⟩, by simp [BestFirst.Frontier.initial_tree], by
      change toLex (0 + ((k + k : ℕ) : ℝ≥0), OrderDual.toDual (0 : ℝ≥0)) = _
      rw [zero_add, ← two_mul]
      simp⟩⟩
    (by omega)
  obtain ⟨hex, O, ⟨sol, hsol, rfl⟩, hO⟩ := hrun
  exact ⟨fun fuel hfuel => hex fuel (by omega), sol, hsol, fun fuel hfuel => hO fuel hfuel⟩

end Cslib.Planning.AStarTieBreaking
