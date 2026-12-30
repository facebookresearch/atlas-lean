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
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

-- A node of probability zero has infinite cost.
private theorem levinCost_eq_top {π : List A → A → ℝ≥0} {n : List A} (hP : pathProb π n = 0) :
    levinCost π n = ⊤ := by
  rw [levinCost, hP, ENNReal.coe_zero]
  exact ENNReal.div_zero (by positivity)

-- A step multiplies the probability of the path by at most one.
private theorem pathProb_cons_le {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) (a : A) (n : List A) :
    pathProb π (a :: n) ≤ pathProb π n := by
  have h1 : π n a ≤ 1 := by simpa using hπ n {a}
  calc pathProb π (a :: n) = π n a * pathProb π n := rfl
    _ ≤ 1 * pathProb π n := mul_le_mul_of_nonneg_right h1 bot_le
    _ = pathProb π n := one_mul _

-- A step does not lower the cost.
private theorem levinCost_cons_le {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) (a : A) (n : List A) :
    levinCost π n ≤ levinCost π (a :: n) := by
  unfold levinCost
  refine ENNReal.div_le_div ?_ (ENNReal.coe_le_coe.2 (pathProb_cons_le hπ a n))
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left le_self_add _

-- The cost does not decrease from a node to the nodes below it.
private theorem levinCost_mono {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) {n m : List A} (h : n <:+ m) :
    levinCost π n ≤ levinCost π m := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => simp
  | cons x l ih => exact ih.trans (levinCost_cons_le hπ x (l ++ n))

-- A cost at most `c` in real form.
private theorem le_mul_of_levinCost_le {π : List A → A → ℝ≥0} {c : ℝ≥0} {n : List A}
    (h : levinCost π n ≤ c) : (n.length + 1 : ℝ) ≤ c * pathProb π n := by
  unfold levinCost at h
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.coe_ne_top)] at h
  have h' : ((n.length + 1 : ℝ≥0) : ℝ≥0∞) ≤ ((c * pathProb π n : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    exact h
  have h'' := ENNReal.coe_le_coe.1 h'
  exact_mod_cast h''

-- A node of a set strictly below another one of a set closed under going up.
private theorem exists_cons_suffix {n m : List A} (h : n <:+ m) (hne : m ≠ n) :
    ∃ a, a :: n <:+ m := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with hl | ⟨l', a, rfl⟩
  · simp [hl] at hne
  · exact ⟨a, l', by simp⟩

-- In a finite set of nodes closed under going up whose costs are at most `c`, the nodes at or below
-- a member `n` number at most `c` times its probability minus its depth.
private theorem ncard_below_add_length_le {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) {N : Set (List A)} (hN : N.Finite)
    (hclosed : ∀ m ∈ N, ∀ n, n <:+ m → n ∈ N) {c : ℝ≥0}
    (hc : ∀ m ∈ N, (m.length + 1 : ℝ) ≤ c * pathProb π m) :
    ∀ n ∈ N, ({m | m ∈ N ∧ n <:+ m}.ncard : ℝ) + n.length ≤ c * pathProb π n := by
  intro n hn
  induction hk : {m | m ∈ N ∧ n <:+ m}.ncard using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hC : {a | a :: n ∈ N}.Finite :=
      hN.preimage fun a _ b _ hab => (List.cons.inj hab).1
    set C := hC.toFinset with hCdef
    have hsub : {m | m ∈ N ∧ n <:+ m} ⊆
        {n} ∪ ⋃ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m} := by
      rintro m ⟨hm, hnm⟩
      by_cases hmn : m = n
      · exact Or.inl hmn
      · obtain ⟨a, ha⟩ := exists_cons_suffix hnm hmn
        refine Or.inr (Set.mem_biUnion (x := a) ?_ ⟨hm, ha⟩)
        rw [hCdef, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact hclosed m hm _ ha
    have hfin : ({n} ∪ ⋃ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m}).Finite := by
      refine (Set.finite_singleton n).union (Set.Finite.biUnion C.finite_toSet fun a _ => ?_)
      exact hN.subset fun m hm => hm.1
    have hcard : {m | m ∈ N ∧ n <:+ m}.ncard ≤
        1 + ∑ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m}.ncard := by
      calc _ ≤ ({n} ∪ ⋃ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ({n} : Set (List A)).ncard + (⋃ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m}).ncard :=
            Set.ncard_union_le _ _
        _ ≤ 1 + ∑ a ∈ C, {m | m ∈ N ∧ (a :: n) <:+ m}.ncard := by
            rw [Set.ncard_singleton]
            exact Nat.add_le_add_left (C.set_ncard_biUnion_le _) 1
    have hchild : ∀ a ∈ C, ({m | m ∈ N ∧ (a :: n) <:+ m}.ncard : ℝ) + (n.length + 1) ≤
        c * pathProb π (a :: n) := by
      intro a ha
      have haN : a :: n ∈ N := by rwa [hCdef, Set.Finite.mem_toFinset] at ha
      have hlt : {m | m ∈ N ∧ (a :: n) <:+ m}.ncard < k := by
        rw [← hk]
        refine Set.ncard_lt_ncard ?_ (hN.subset fun m hm => hm.1)
        refine ⟨fun m hm => ⟨hm.1, (List.suffix_cons a n).trans hm.2⟩, fun h => ?_⟩
        have := (h ⟨hn, List.suffix_refl n⟩).2.length_le
        simp at this
      have := ih _ hlt (a :: n) haN rfl
      simpa [add_assoc] using this
    have hsum : (∑ a ∈ C, π n a) ≤ 1 := hπ n C
    have hcn : (0 : ℝ) ≤ c * pathProb π n := by positivity
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · have h1 : k ≤ 1 := by
        rw [← hk]
        simpa [hCe] using hcard
      have := hc n hn
      have h1' : (k : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · have hk' : (k : ℝ) ≤ 1 + ∑ a ∈ C, ({m | m ∈ N ∧ (a :: n) <:+ m}.ncard : ℝ) := by
        rw [← hk]
        exact_mod_cast hcard
      have hb : ∑ a ∈ C, ({m | m ∈ N ∧ (a :: n) <:+ m}.ncard : ℝ) ≤
          ∑ a ∈ C, ((c : ℝ) * (pathProb π (a :: n) : ℝ) - ((n.length : ℝ) + 1)) :=
        Finset.sum_le_sum fun a ha => by linarith [hchild a ha]
      have hc' : ∑ a ∈ C, ((c : ℝ) * (pathProb π (a :: n) : ℝ) - ((n.length : ℝ) + 1)) ≤
          (c : ℝ) * (pathProb π n : ℝ) - ((n.length : ℝ) + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcardC : (1 : ℝ) ≤ C.card := by exact_mod_cast hCne.card_pos
        have hs : ∑ a ∈ C, (c : ℝ) * (pathProb π (a :: n) : ℝ) ≤
            (c : ℝ) * (pathProb π n : ℝ) := by
          have : ∑ a ∈ C, (c : ℝ) * (pathProb π (a :: n) : ℝ) =
              (c : ℝ) * (pathProb π n : ℝ) * ∑ a ∈ C, (π n a : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [pathProb, NNReal.coe_mul]
            ring
          rw [this]
          have hs' : ∑ a ∈ C, (π n a : ℝ) ≤ 1 := by exact_mod_cast hsum
          nlinarith
        have hlen : (0 : ℝ) ≤ n.length + 1 := by positivity
        nlinarith
      linarith

-- A finite set of nodes closed under going up, all of cost at most `c`, has at most `⌊c⌋`
-- elements.
private theorem ncard_le_floor_of_closed {π : List A → A → ℝ≥0}
    (hπ : ∀ n (s : Finset A), ∑ a ∈ s, π n a ≤ 1) {N : Set (List A)} (hN : N.Finite)
    (hclosed : ∀ m ∈ N, ∀ n, n <:+ m → n ∈ N) {c : ℝ≥0}
    (hc : ∀ m ∈ N, levinCost π m ≤ c) : N.ncard ≤ ⌊c⌋₊ := by
  rcases N.eq_empty_or_nonempty with hNe | ⟨m, hm⟩
  · simp [hNe]
  · have hroot : [] ∈ N := hclosed m hm [] List.nil_suffix
    have h := ncard_below_add_length_le hπ hN hclosed (fun m hm => le_mul_of_levinCost_le (hc m hm))
      [] hroot
    have hset : {m | m ∈ N ∧ ([] : List A) <:+ m} = N := by
      ext m
      simp
    rw [hset] at h
    simp only [List.length_nil, Nat.cast_zero, add_zero, pathProb, NNReal.coe_one,
      mul_one] at h
    exact Nat.le_floor (by exact_mod_cast h)

-- The nodes at or above a node of a list are finitely many.
private theorem finite_suffixes (t : List A) : {n | n <:+ t}.Finite := by
  refine ((Set.finite_le_nat t.length).image fun k => t.drop k).subset fun n hn => ?_
  refine ⟨t.length - n.length, Nat.sub_le _ _, ?_⟩
  exact (List.suffix_iff_eq_drop.1 hn).symm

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
  have hmono : ∀ n m : List A, n <:+ m → levinCost π n ≤ levinCost π m :=
    fun n m h => levinCost_mono hπ h
  set S := {n : List A | levinCost π n ≤ c} with hS
  have hsub : ∀ T ⊆ S, T.Finite → T.ncard ≤ ⌊c⌋₊ := by
    intro T hT hTfin
    set U := ⋃ t ∈ T, {n | n <:+ t} with hU
    have hUfin : U.Finite := Set.Finite.biUnion hTfin fun t _ => finite_suffixes t
    have hUS : ∀ m ∈ U, levinCost π m ≤ c := by
      intro m hm
      simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq] at hm
      obtain ⟨t, ht, hmt⟩ := hm
      exact (hmono m t hmt).trans (hT ht)
    have hUclosed : ∀ m ∈ U, ∀ n, n <:+ m → n ∈ U := by
      intro m hm n hnm
      simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨t, ht, hmt⟩ := hm
      exact ⟨t, ht, hnm.trans hmt⟩
    have hTU : T ⊆ U := fun t ht => Set.mem_biUnion ht (List.suffix_refl t)
    exact (Set.ncard_le_ncard hTU hUfin).trans (ncard_le_floor_of_closed hπ hUfin hUclosed hUS)
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hTfin, hTcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf (⌊c⌋₊ + 1)
    have := hsub T hT hTfin
    omega
  exact ⟨hmono, hfin, hsub S subset_rfl hfin⟩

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
    exact (hmin n hn).trans (levinCost_mono hπ hng)
  · rw [levinCost_eq_coe hP]
    exact (levinCost_mono_and_ncard_le π hπ _).2.2

-- The example policy on two actions: at the root the first action has probability 3/5 and the
-- second 2/5; elsewhere the first action has probability 1.
private theorem pathProb_example_le (π : List (Fin 2) → Fin 2 → ℝ≥0)
    (hπ : π = fun n a => if n = [] then (if a = 0 then 3 / 5 else 2 / 5)
      else if a = 0 then 1 else 0)
    (hsum : ∀ n (s : Finset (Fin 2)), ∑ a ∈ s, π n a ≤ 1) :
    ∀ n, n ≠ [] → pathProb π n ≤ 3 / 5 := by
  intro n hn
  induction n with
  | nil => exact absurd rfl hn
  | cons a n ih =>
    rcases n with _ | ⟨b, n⟩
    · subst hπ
      fin_cases a
      · simp [pathProb]
      · simp only [pathProb]
        rw [← NNReal.coe_le_coe]
        norm_num
    · exact (pathProb_cons_le hsum a (b :: n)).trans (ih (List.cons_ne_nil b n))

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
        (fun k => List.replicate k ()) '' ↑(Finset.range ⌊c⌋₊) := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
      rw [levinCost_eq_coe (by simp [hP]), hP, div_one, ENNReal.coe_le_coe]
      constructor
      · intro h
        refine ⟨n.length, ?_, ?_⟩
        · have : n.length + 1 ≤ ⌊c⌋₊ := Nat.le_floor (by exact_mod_cast h)
          omega
        · exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
      · rintro ⟨k, hk, rfl⟩
        rw [List.length_replicate]
        have : ((k + 1 : ℕ) : ℝ≥0) ≤ c := (Nat.le_floor_iff bot_le).1 (by omega)
        exact_mod_cast this
    rw [hset, Set.ncard_image_of_injective _ (List.replicate_left_injective ()),
      Set.ncard_coe_finset, Finset.card_range]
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
    have hcost1 : levinCost π [1] = 5 := by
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
    · ext n
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hcost1]
      constructor
      · intro h
        have hlen : n.length ≤ 2 := by
          by_cases hn : n = []
          · simp [hn]
          · by_cases hP0 : pathProb π n = 0
            · rw [levinCost_eq_top hP0] at h
              exact absurd h (by simp)
            · rw [levinCost_eq_coe hP0] at h
              have h' : (n.length + 1 : ℝ≥0) / pathProb π n ≤ 5 := by exact_mod_cast h
              rw [div_le_iff₀ (pos_iff_ne_zero.2 hP0)] at h'
              have hle := pathProb_example_le π rfl hsum n hn
              have h3 : (n.length + 1 : ℝ≥0) ≤ 3 := by
                calc (n.length + 1 : ℝ≥0) ≤ 5 * pathProb π n := h'
                  _ ≤ 5 * (3 / 5) := mul_le_mul_of_nonneg_left hle bot_le
                  _ = 3 := by norm_num
              have : (n.length : ℝ≥0) ≤ 2 := by
                have h3' : ((n.length : ℝ) + 1) ≤ 3 := by exact_mod_cast h3
                have : (n.length : ℝ) ≤ 2 := by linarith
                exact_mod_cast this
              exact_mod_cast this
        rcases n with _ | ⟨a, _ | ⟨b, _ | ⟨c, n⟩⟩⟩
        · exact Or.inl rfl
        · fin_cases a
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · fin_cases a <;> fin_cases b
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso
            change levinCost π [0, 1] ≤ 5 at h
            have hP : pathProb π [0, 1] = 2 / 5 := by simp [π, pathProb]
            rw [levinCost_eq_coe (by rw [hP]; norm_num), hP] at h
            have h' : ((([0, 1] : List (Fin 2)).length + 1 : ℝ≥0) / (2 / 5) : ℝ≥0) ≤ 5 := by
              exact_mod_cast h
            rw [← NNReal.coe_le_coe] at h'
            norm_num at h'
          all_goals
            exfalso
            rw [levinCost_eq_top (by simp [π, pathProb])] at h
            exact absurd h (by simp)
        · simp at hlen
      · have h0 : pathProb π [0] = 3 / 5 := by simp [π, pathProb]
        have h00 : pathProb π [0, 0] = 3 / 5 := by simp [π, pathProb]
        rintro (rfl | rfl | rfl | rfl)
        · rw [levinCost_eq_coe (by simp [pathProb])]
          simp [pathProb]
        · rw [levinCost_eq_coe (by rw [h0]; norm_num), h0]
          have h5 : ((([0] : List (Fin 2)).length + 1 : ℝ≥0) / (3 / 5) : ℝ≥0) ≤ 5 := by
            rw [← NNReal.coe_le_coe]
            norm_num
          exact_mod_cast h5
        · rw [levinCost_eq_coe (by rw [h00]; norm_num), h00]
          norm_num
        · exact hcost1.le

end Cslib.Planning.LevinTreeSearch
