/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.BestFirstSearch
public import Mathlib.Data.FinEnum
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Levin tree search

A model, such as a language model, gives probabilities to the possible next steps of a partial
solution, with a sum of at most $1$ over every finite set of steps, and a solution is a path in the
tree of step sequences. Levin tree search expands the nodes of this tree in increasing order of the
cost $(d + 1)/\pi$, where $d$ is the depth of the node and $\pi$ the probability that the model
gives to the path that leads to it. Which nodes can it remove before it reaches a goal of depth $d$
and probability $\pi > 0$? When the possible steps are finitely many, only nodes of cost at most
that of the goal; and, whatever the number of steps at each node, at most $(d + 1)/\pi$ nodes have
such a cost. Infinitely many nodes, on the other hand, can be more probable than the goal.

**Setting.** A node is a finite sequence of actions, the root being the empty sequence, of depth
$0$. A policy gives, at every node $n$, weights $\pi(n, a) \ge 0$ to the actions $a$, whose sum
over every finite set of actions is at most $1$. The probability $P(n)$ of a node is the product of
the weights along its path, and its cost is $(|n| + 1)/P(n)$, read as $\infty$ when $P(n) = 0$,
where $|n|$ is the depth.

* `pathProb`: the probability of a node.
* `levinCost`: the cost of a node.
* `levinProblem`, `instFinEnumAction`: the tree of action sequences with a decidable goal predicate
  as a deterministic search problem, and its actions listed given a finite enumeration.
* `levinCost_mono_and_ncard_le`: for every policy whose weights sum to at most $1$ over every
  finite set of actions, the cost does not decrease from a node to the nodes below it, and for
  every real $c \ge 0$ the nodes of cost at most $c$ are finitely many, at most $\lfloor c \rfloor$.
* `levinCost_le_of_select`: for finitely many listed actions, a decidable goal test and such a
  policy, best-first tree search ordered by the cost selects, from every frontier that it reaches by
  continuing steps, only nodes of cost at most that of every goal node $g$; when $P(g) > 0$ these
  nodes number at most $\lfloor (|g| + 1)/P(g) \rfloor$.
* `ncard_eq_floor_and_probability_order`: with one action of weight $1$, exactly
  $\lfloor c \rfloor$ nodes have cost at most $c$, for every real $c \ge 0$; with two actions of
  weights $3/5$ and $2/5$ at the root and $1$ and $0$ elsewhere, infinitely many nodes are more
  probable than the node of the second action at the root, while exactly $4$ nodes have cost at
  most its cost, $5$.

**Reading.** The root counts as a node: a node of depth $d$ has $d + 1$ nodes on its path, the root
and itself included, and this is why the cost has $d + 1$. For a goal of depth $d$ and probability
$p > 0$, at most $\lfloor (d + 1)/p \rfloor$ distinct nodes, the root and the goal included, have
cost at most that of the goal. With finitely many listed actions and a decidable goal test, every
selection from a frontier reached by continuing steps has this cost bound. A policy that gives the
right action weight $9/10$ at each of $10$ steps gives the goal probability $(9/10)^{10}$, and at
most $\lfloor 11/(9/10)^{10} \rfloor = 31$ nodes have cost at most that of the goal, for two actions
per step as for infinitely many. The bound $\lfloor c \rfloor$ is reached by a single chain of
weight $1$. In the example with two actions, infinitely many nodes are more probable than the goal,
while only $4$ nodes have cost at most that of the goal.

## References

* L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-agent policy tree search with
  guarantees*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018).
* L. A. Levin, *Universal sequential search problems*, Problems of Information Transmission 9
  (1973).
* L. Orseau and L. H. S. Lelis, *Policy-guided heuristic search with guarantees*, Proceedings of
  the AAAI Conference on Artificial Intelligence 35 (2021).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Cslib.Planning.LevinTreeSearch

open Cslib.Planning.DeterministicSearch

variable {A : Type*}

/-- **Path weight of a node under nonnegative action weights.** For nonnegative action weights
$\pi(n,a)$ at each node $n$, the path weight $P(n)$ is the product of the weights along the path
from the root: $1$ at the root and $\pi(n,a)P(n)$ at the node reached from $n$ by $a$. Nodes are
written with the last action first. The path weight represents a probability when every finite sum
of action weights at each node is at most $1$.

Source: the probability of a node under a policy of L. Orseau, L. H. S. Lelis, T. Lattimore and
T. Weber, *Single-agent policy tree search with guarantees*, Advances in Neural Information
Processing Systems 31 (NeurIPS 2018); written here with the last action first. -/
def pathProb (π : List A → A → ℝ≥0) : List A → ℝ≥0
  | [] => 1
  | a :: n => π n a * pathProb π n

/-- **The cost of a node in Levin tree search.** For nonnegative action weights and a node $n$ of
depth $|n|$, let $P(n)$ be the product of the weights along its path. The cost is $(|n| + 1)/P(n)$
in $[0, \infty]$, with value $\infty$ when $P(n) = 0$.

Source: in substance, the depth-over-probability order of Levin tree search is in L. Orseau, L. H.
S. Lelis, T. Lattimore and T. Weber, *Single-agent policy tree search with guarantees*, Advances in
Neural Information Processing Systems 31 (NeurIPS 2018); written here with the root included in the
numerator. The order by time over probability is that of L. A. Levin, *Universal sequential search
problems*, Problems of Information Transmission 9 (1973), for universal search. -/
noncomputable def levinCost (π : List A → A → ℝ≥0) (n : List A) : ℝ≥0∞ :=
  (n.length + 1 : ℝ≥0∞) / (pathProb π n : ℝ≥0∞)

-- The cost of a node of positive probability, as a nonnegative real number.
private theorem levinCost_eq_coe {π : List A → A → ℝ≥0} {n : List A} (hP : pathProb π n ≠ 0) :
    levinCost π n = (((n.length + 1 : ℝ≥0) / pathProb π n : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div hP, levinCost]
  push_cast
  rfl

-- A node costs at most a real `c ≥ 0` exactly when its depth plus one is at most `c` times its
-- probability.
private theorem levinCost_le_iff {π : List A → A → ℝ≥0} {c : ℝ≥0} {n : List A} :
    levinCost π n ≤ c ↔ (n.length + 1 : ℝ≥0) ≤ c * pathProb π n := by
  rw [levinCost, ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top)]
  exact_mod_cast Iff.rfl

-- When the weights at every node sum to at most one over every finite set of actions, the
-- probability does not increase from a node to the nodes below it.
private theorem pathProb_le_of_suffix {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) {n m : List A} (h : n <:+ m) :
    pathProb π m ≤ pathProb π n := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => rfl
  | cons a l ih => exact (mul_le_of_le_one_left' (by simpa using hπ (l ++ n) {a})).trans ih

-- A node of a set strictly below another one of a set closed under going up.
private theorem exists_cons_suffix {n m : List A} (h : n <:+ m) (hne : m ≠ n) :
    ∃ a, a :: n <:+ m := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with hl | ⟨l', a, rfl⟩
  · simp [hl] at hne
  · exact ⟨a, l', by simp⟩

-- When the weights at every node sum to at most one over every finite set of actions, in a finite
-- set of nodes closed under going up whose costs are at most a real `c ≥ 0`, the nodes at or below
-- a member `n` number at most `c` times its probability minus its depth.
private theorem card_below_add_length_le [DecidableEq A] {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) {N : Finset (List A)}
    (hclosed : ∀ m ∈ N, ∀ n, n <:+ m → n ∈ N) {c : ℝ≥0} (hc : ∀ m ∈ N, levinCost π m ≤ c) :
    ∀ n ∈ N, ({m ∈ N | n <:+ m}.card + n.length : ℝ≥0) ≤ c * pathProb π n := by
  intro n hn
  induction hk : {m ∈ N | n <:+ m}.card using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    set C := N.preimage (· :: n) (by simp [Set.InjOn])
    have hcard : k ≤ ∑ a ∈ C, {m ∈ N | a :: n <:+ m}.card + 1 := by
      rw [← hk]
      refine (Finset.card_le_card fun m hm => ?_).trans ((Finset.card_insert_le n _).trans
        (Nat.add_le_add_right Finset.card_biUnion_le 1))
      obtain ⟨hm, hnm⟩ := Finset.mem_filter.1 hm
      by_cases hmn : m = n
      · exact Finset.mem_insert.2 (.inl hmn)
      · obtain ⟨a, ha⟩ := exists_cons_suffix hnm hmn
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
          ⟨a, Finset.mem_preimage.2 (hclosed m hm _ ha), Finset.mem_filter.2 ⟨hm, ha⟩⟩)
    have hchild : ∀ a ∈ C, ({m ∈ N | a :: n <:+ m}.card + (n.length + 1) : ℝ≥0) ≤
        c * pathProb π (a :: n) := by
      intro a ha
      have hlt : {m ∈ N | a :: n <:+ m}.card < k := by
        rw [← hk]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨n, by simp [hn], ?_⟩)
        · exact Finset.monotone_filter_right N fun m _ h => (List.suffix_cons a n).trans h
        · exact fun h => absurd (Finset.mem_filter.1 h).2.length_le (by simp)
      simpa using ih _ hlt (a :: n) (Finset.mem_preimage (f := (· :: n)).1 ha) rfl
    rcases C.eq_empty_or_nonempty with hCe | ⟨a, ha⟩
    · refine le_trans ?_ (levinCost_le_iff.1 (hc n hn))
      rw [hCe, Finset.sum_empty] at hcard
      exact_mod_cast (by omega : k + n.length ≤ n.length + 1)
    · calc (k + n.length : ℝ≥0)
          ≤ ∑ a ∈ C, ({m ∈ N | a :: n <:+ m}.card + (n.length + 1) : ℝ≥0) := by
            have := Finset.single_le_sum (f := fun _ => n.length + 1) (fun _ _ => Nat.zero_le _) ha
            rw [Finset.sum_add_distrib]
            exact_mod_cast (by omega : k + n.length ≤ _)
        _ ≤ ∑ a ∈ C, π n a * (c * pathProb π n) :=
            Finset.sum_le_sum fun a ha => (hchild a ha).trans_eq (mul_left_comm ..)
        _ ≤ c * pathProb π n := by
            rw [← Finset.sum_mul]
            exact mul_le_of_le_one_left' (hπ n C)

/-- **For nonnegative action weights whose sum over every finite set at each node is at most $1$, at
most $\lfloor c \rfloor$ nodes have Levin cost at most $c$ for every real $c \ge 0$.** Let $\pi$ be
a policy whose weights $\pi(n, a) \ge 0$ at every node $n$ sum to at most $1$ over every finite set
of actions, and let $c \ge 0$ be a real number. Then:

1. the cost of a node is at most the cost of every node below it;
2. the nodes of cost at most $c$ are finitely many;
3. there are at most $\lfloor c \rfloor$ of them.

Source: in substance, the count of the nodes that Levin tree search can expand before a goal, of L.
Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-agent policy tree search with
guarantees*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018); written here for
every finite cost threshold, with the root counted and any set of actions. Derived here: the proof.
-/
theorem levinCost_mono_and_ncard_le (π : List A → A → ℝ≥0)
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) (c : ℝ≥0) :
    (∀ n m : List A, n <:+ m → levinCost π n ≤ levinCost π m) ∧
      {n : List A | levinCost π n ≤ c}.Finite ∧
      {n : List A | levinCost π n ≤ c}.ncard ≤ ⌊c⌋₊ := by
  classical
  have hmono : ∀ n m : List A, n <:+ m → levinCost π n ≤ levinCost π m := fun n m h =>
    ENNReal.div_le_div (by gcongr; exact h.length_le)
      (ENNReal.coe_le_coe.2 (pathProb_le_of_suffix hπ h))
  have hcard : ∀ T : Finset (List A), (∀ t ∈ T, levinCost π t ≤ c) → T.card ≤ ⌊c⌋₊ := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    have hU : ∀ n, n ∈ T.biUnion (fun t => t.tails.toFinset) ↔ ∃ t ∈ T, n <:+ t := by simp
    have h := card_below_add_length_le hπ
      (fun m hm n hnm => (hU n).2 (((hU m).1 hm).imp fun _ h => ⟨h.1, hnm.trans h.2⟩))
      (fun m hm => let ⟨t, ht, hmt⟩ := (hU m).1 hm; (hmono m t hmt).trans (hT t ht))
      [] ((hU _).2 ⟨t, ht, List.nil_suffix⟩)
    exact (Finset.card_le_card fun t ht => (hU t).2 ⟨t, ht, List.suffix_refl t⟩).trans
      (Nat.le_floor (by simpa [pathProb] using h))
  have hfin : {n : List A | levinCost π n ≤ c}.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊c⌋₊ + 1)
    have := hcard T hT
    omega
  exact ⟨hmono, hfin, Set.ncard_eq_toFinset_card _ hfin ▸ hcard _ (by simp)⟩

/-- **The tree of action sequences as a search problem.** For a set $G$ of nodes with a decidable
membership, the deterministic search problem whose states are the nodes, finite sequences of actions
with the last action first, whose start is the root, whose actions at every node are all the
actions, the action $a$ leading from $n$ to the list obtained by putting $a$ at the front of $n$,
whose goals are the nodes of $G$, and whose steps cost $1$ each.

Source: introduced here as notation. -/
def levinProblem (G : List A → Prop) [DecidablePred G] : Problem (List A) where
  initial := []
  Action _ := A
  step n a := a :: n
  goal := G
  goalDecidable := inferInstance
  stepCost _ _ := 1

/-- **The actions at a node, listed.** For a finite listed set of actions and a decidable goal
predicate, the listing of the actions at every node of the tree of action sequences.

Source: introduced here as notation. -/
instance instFinEnumAction [FinEnum A] (G : List A → Prop) [DecidablePred G] (n : List A) :
    FinEnum ((levinProblem G).Action n) :=
  inferInstanceAs (FinEnum A)

section TreeSteps

variable {State : Type*} (P : Problem State)

-- The children that expanding a node appends, one per action in enumeration order.
private noncomputable def children [∀ s, FinEnum (P.Action s)] (n : BestFirst.Node P) :
    List (BestFirst.Node P) :=
  (FinEnum.toList (P.Action n.state)).map fun a =>
    ⟨P.step n.state a, fun tail => n.prefixPlan (.cons a tail), n.cost + P.stepCost n.state a⟩

-- Admitting children in tree mode appends them.
private theorem foldl_enqueue_tree_openNodes [DecidableEq State] (l : List (BestFirst.Node P))
    (F : BestFirst.Frontier P) :
    (l.foldl (BestFirst.Frontier.enqueue P .tree) F).openNodes = F.openNodes ++ l := by
  induction l generalizing F with
  | nil => simp
  | cons c l ih =>
    obtain ⟨nodes, reached⟩ := F
    rw [List.foldl_cons, ih, BestFirst.Frontier.enqueue_tree]
    simp

-- Expanding a node in tree mode appends its children.
private theorem expand_tree_openNodes [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (F : BestFirst.Frontier P) (n : BestFirst.Node P) :
    (BestFirst.Frontier.expand P .tree F n).openNodes = F.openNodes ++ children P n := by
  obtain ⟨nodes, reached⟩ := F
  obtain ⟨s, b, g⟩ := n
  rw [BestFirst.Frontier.expand_eq, foldl_enqueue_tree_openNodes]
  rfl

-- The selected index holds a node whose score is least among the open nodes.
private theorem select_spec {Score : Type*} [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) {nodes : List (BestFirst.Node P)} {idx : ℕ}
    (hi : BestFirst.Frontier.select P score nodes = some idx) :
    ∃ n, nodes[idx]? = some n ∧ ∀ m ∈ nodes,
      score n.state (n.prefixPlan (.nil n.state)) n.cost ≤
        score m.state (m.prefixPlan (.nil m.state)) m.cost := by
  rw [BestFirst.Frontier.select_eq, Option.map_eq_some_iff] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  have hle : ∀ x ∈ (nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, idx) =>
      (toLex (score s (buildPlan (.nil s)) g, idx) : Score ×ₗ ℕ)), k ≤ x :=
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

-- A step that continues removes a selected node that is not a goal and appends its children.
private theorem advance_ok [DecidableEq State] [∀ s, FinEnum (P.Action s)] {Score : Type*}
    [LinearOrder Score] (score : State → P.Plan P.initial → ℝ≥0 → Score)
    {F F' : BestFirst.Frontier P}
    (h : BestFirst.Frontier.advance P score .tree F = .ok F') :
    ∃ idx m, BestFirst.Frontier.select P score F.openNodes = some idx ∧ F.openNodes[idx]? = some m ∧
      ¬ P.goal m.state ∧ F'.openNodes = F.openNodes.eraseIdx idx ++ children P m := by
  obtain ⟨nodes, reached⟩ := F
  rw [BestFirst.Frontier.advance_eq] at h
  cases hs : BestFirst.Frontier.select P score nodes with
  | none => simp [hs] at h
  | some idx =>
    cases hm : nodes[idx]? with
    | none => simp [hs, List.head?_drop, hm] at h
    | some m =>
      obtain ⟨st, b, g⟩ := m
      simp only [hs, Option.bind_some, List.head?_drop, hm, Option.map_some] at h
      by_cases hgoal : P.goal st
      · simp [hgoal] at h
      · simp only [hgoal, ↓reduceIte, Except.ok.injEq] at h
        refine ⟨idx, ⟨st, b, g⟩, rfl, hm, hgoal, ?_⟩
        rw [← h, expand_tree_openNodes]

end TreeSteps

/-- **For finitely many listed actions, a decidable goal test and a policy whose weights at every
node sum to at most $1$, Levin tree search selects from each reachable frontier only nodes of Levin
cost at most that of every goal.** Let the actions be finitely many and listed, let $\pi$ be a
policy whose weights $\pi(n, a) \ge 0$ at every node $n$ sum to at most $1$ over every finite set of
actions, let $G$ be a set of goal nodes with decidable membership, and let $g \in G$. Consider
best-first tree search in the tree of action sequences with goals $G$, ordered by the cost
$(|n| + 1)/P(n)$: it starts with the root as only open node, and each step selects an open node of
least cost, ties broken by earliest insertion, reports success if the selected node is a goal, and
otherwise removes it and appends its children. Then:

1. in every frontier obtained from the start by continuing steps, any node selected at the next step
   has cost at most that of $g$;
2. if $P(g) > 0$, at most $\lfloor (|g| + 1)/P(g) \rfloor$ nodes have cost at most that of $g$.

Source: in substance, L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-agent policy
tree search with guarantees*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
for policy tree search ordered by depth over path probability; written here for the cost with the
root counted and for best-first tree search with insertion order for ties, and the proof is derived
here. -/
theorem levinCost_le_of_select [FinEnum A] (π : List A → A → ℝ≥0)
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) (G : List A → Prop) [DecidablePred G]
    {g : List A} (hg : G g) :
    (∀ F : BestFirst.Frontier (levinProblem G),
      Relation.ReflTransGen
        (fun F F' => BestFirst.Frontier.advance (levinProblem G)
          (fun s _ _ => levinCost π s) .tree F = .ok F')
        (BestFirst.Frontier.initial (levinProblem G) .tree) F →
      ∀ (idx : ℕ) (m : BestFirst.Node (levinProblem G)),
        BestFirst.Frontier.select (levinProblem G) (fun s _ _ => levinCost π s)
          F.openNodes = some idx →
        F.openNodes[idx]? = some m → levinCost π m.state ≤ levinCost π g) ∧
      (pathProb π g ≠ 0 → {n | levinCost π n ≤ levinCost π g}.ncard ≤
        ⌊((g.length + 1 : ℝ≥0) / pathProb π g)⌋₊) := by
  refine ⟨fun F hF => ?_, fun hP => ?_⟩
  · have hinv : ∃ n ∈ F.openNodes, n.state <:+ g := by
      induction hF with
      | refl =>
        exact ⟨⟨(levinProblem G).initial, id, 0⟩, by simp [BestFirst.Frontier.initial_tree],
          List.nil_suffix⟩
      | tail _ hstep ih =>
        obtain ⟨n, hn, hng⟩ := ih
        obtain ⟨j, k, -, hk, hgoal, hopen⟩ := advance_ok (levinProblem G) _ hstep
        rw [hopen]
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hn
        by_cases hjj : j' = j
        · subst hjj
          have hnk : n = k := Option.some.inj (hj'.symm.trans hk)
          subst hnk
          have hne : g ≠ n.state := fun h => hgoal (h ▸ hg)
          obtain ⟨a, ha⟩ := exists_cons_suffix hng hne
          refine ⟨⟨a :: n.state, fun tail => n.prefixPlan (.cons a tail), n.cost + 1⟩,
            List.mem_append_right _ ?_, ha⟩
          simp only [children, List.mem_map]
          exact ⟨a, FinEnum.mem_toList a, rfl⟩
        · exact ⟨n, List.mem_append_left _ (List.mem_eraseIdx_iff_getElem?.2 ⟨j', hjj, hj'⟩), hng⟩
    intro idx m hi hm
    obtain ⟨n, hn, hng⟩ := hinv
    obtain ⟨m', hm', hmin⟩ := select_spec (levinProblem G) (fun s _ _ => levinCost π s) hi
    have hmm : m' = m := Option.some.inj (hm'.symm.trans hm)
    subst hmm
    exact (hmin n hn).trans ((levinCost_mono_and_ncard_le π hπ 0).1 _ _ hng)
  · rw [levinCost_eq_coe hP]
    exact (levinCost_mono_and_ncard_le π hπ _).2.2

/-- **With one action of weight $1$, exactly $\lfloor c \rfloor$ nodes have cost at most $c$ for
every real $c \ge 0$; and with two actions, infinitely many nodes can be more probable than a node
of cost $5$.** For the actions of a one-point set and the policy that gives the only action weight
$1$:

1. the weights sum to at most $1$ over every finite set of actions;
2. for every real $c \ge 0$, exactly $\lfloor c \rfloor$ nodes have cost at most $c$.

For two actions $0$ and $1$ and the policy that gives them weights $3/5$ and $2/5$ at the root and
weights $1$ and $0$ at every other node:

3. the weights sum to at most $1$ over every finite set of actions;
4. infinitely many nodes are more probable than the node of action $1$ at the root;
5. the nodes of cost at most that of this node are exactly the root, the node of action $0$, the
   node of two actions $0$ and the node of action $1$.

Source: derived here. -/
theorem ncard_eq_floor_and_probability_order :
    (∀ (_n : List Unit) (s : Finset Unit), ∑ _a ∈ s, (1 : ℝ≥0) ≤ 1) ∧
      (∀ c : ℝ≥0, {n : List Unit | levinCost (fun _ _ => 1) n ≤ c}.ncard = ⌊c⌋₊) ∧
      let π : List (Fin 2) → Fin 2 → ℝ≥0 := fun n a =>
        if n = [] then (if a = 0 then 3 / 5 else 2 / 5) else if a = 0 then 1 else 0
      (∀ n (s : Finset (Fin 2)), ∑ a ∈ s, π n a ≤ 1) ∧
        {n | pathProb π [1] < pathProb π n}.Infinite ∧
        {n | levinCost π n ≤ levinCost π [1]} = {[], [0], [0, 0], [1]} := by
  refine ⟨fun _ s => ?_, fun c => ?_, ?_⟩
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_univ s
  · have hP : ∀ n : List Unit, pathProb (fun _ _ => 1) n = 1 := by
      intro n
      induction n with
      | nil => rfl
      | cons a n ih => simp [pathProb, ih]
    have hset : {n : List Unit | levinCost (fun _ _ => 1) n ≤ c} =
        List.length ⁻¹' ↑(Finset.range ⌊c⌋₊) := by
      ext n
      simpa [levinCost_le_iff, hP] using (Nat.le_floor_iff' n.length.succ_ne_zero).symm
    rw [hset, Set.ncard_preimage_of_injective_subset_range List.length_injective
      fun k _ => ⟨List.replicate k (), List.length_replicate⟩, Set.ncard_coe_finset,
      Finset.card_range]
  · intro π
    have hsum : ∀ n (s : Finset (Fin 2)), ∑ a ∈ s, π n a ≤ 1 := by
      intro n s
      calc ∑ a ∈ s, π n a ≤ ∑ a, π n a := Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
        _ ≤ 1 := by
          rw [Fin.sum_univ_two]
          by_cases hn : n = []
          · have h35 : π n 0 + π n 1 = 3 / 5 + 2 / 5 := by simp [π, hn]
            rw [h35, ← NNReal.coe_le_coe]
            push_cast
            norm_num
          · have h10 : π n 0 + π n 1 = 1 := by simp [π, hn]
            rw [h10]
    have h1 : pathProb π [1] = 2 / 5 := by simp [π, pathProb]
    have hcost1 : levinCost π [1] = (5 : ℝ≥0) := by
      rw [levinCost_eq_coe (by rw [h1]; norm_num), h1]
      norm_num
    refine ⟨hsum, ?_, ?_⟩
    · have hrep : ∀ k : ℕ, pathProb π (List.replicate (k + 1) 0) = 3 / 5 := by
        intro k
        induction k with
        | zero => simp [π, pathProb]
        | succ k ih =>
          rw [List.replicate_succ, pathProb, ih]
          simp [π, List.replicate_succ]
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => List.replicate (k + 1) 0)
        (fun k l h => by simpa using h) fun k => ?_
      simp only [Set.mem_ofPred_eq, h1, hrep]
      norm_num
    · have hle : ∀ a n, pathProb π (a :: n) ≤ 3 / 5 := by
        intro a n
        induction n generalizing a with
        | nil =>
          fin_cases a
          · simp [π, pathProb]
          · exact h1.trans_le (by gcongr; norm_num)
        | cons b n ih => exact (pathProb_le_of_suffix hsum (List.suffix_cons a _)).trans (ih b)
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hcost1,
        levinCost_le_iff]
      rcases n with _ | ⟨a, _ | ⟨b, _ | ⟨d, n⟩⟩⟩
      · simp [pathProb]
      · fin_cases a <;> simp [π, pathProb] <;> norm_num
      · fin_cases a <;> fin_cases b <;> simp [π, pathProb] <;> norm_num
      · refine iff_of_false (fun h => ?_) (by simp)
        have := h.trans (mul_le_mul_right (hle a (b :: d :: n)) 5)
        norm_num at this
        norm_cast at this

end Cslib.Planning.LevinTreeSearch
