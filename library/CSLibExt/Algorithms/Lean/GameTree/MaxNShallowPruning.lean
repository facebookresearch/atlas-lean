/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInduction
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shallow pruning in max^n search when $v_i + v_j \le S$ for every leaf and every two players

**Question.** In a game of perfect information between several players, each leaf of the game tree
gives a payoff to every player, and the max^n search computes backward induction: at each node the
player to move takes a child whose value is largest for that player. Alpha-beta pruning needs two
players with opposite payoffs. With several players, can a search still skip children?

**Setting.** A finite game tree of perfect information, with real payoff vectors at the leaves and
at least one child at every node. Fix a real $S$ with $v_i + v_j \le S$ for every leaf payoff $v$
and every two players $i \ne j$, for instance nonnegative payoffs of sum at most $S$. The search
scans the children of a node in order and keeps the first child of largest value for the player $p$
to move: a later child replaces it only when it is strictly better, so ties are broken by the first
child. When the parent's player $i \ne p$ already has $x$ and $p$ has found $y \ge S - x$, whatever
$p$ finally takes gives $i$ at most $S - y \le x$, so the node stops scanning. Such a stop is
shallow pruning: each node uses only the bound of its parent.

* `PairBound`, `leafCount`: the condition on the leaves and the number of leaves.
* `Cuts`, `scanChildren`, `search`, `shallowSearch`, `deepSearch`: the stopping test, the scan of
  the children, the search with bounds and its count of evaluated leaves, shallow pruning, and
  deep pruning, which passes the bounds of all ancestors.
* `exists_isBackwardInduction_shallowSearch`, `exists_isSubgamePerfect_shallowSearch`: under the
  condition, shallow pruning returns the outcome of a backward-induction profile, so of a
  subgame-perfect one, with any ties.
* `search_count_le`: the search evaluates at most every leaf once.
* `counterTree`, `pairBound_counterTree`, `deepSearch_counterTree`: a tree for three players with
  $S = 10$ on which deep pruning returns a vector different from the outcome of every
  backward-induction profile.

**Reading.** For one player there is no pair: nothing is cut and the search is plain max^n. Shallow
pruning can skip leaves (tests). On the tree of the counterexample deep pruning fails: the
grandparent's bound stops a node whose true value would change the choice of the player between.

## References

* C. A. Luckhardt and K. B. Irani, *An algorithmic solution of N-person games*, AAAI 1986.
* R. E. Korf, *Multi-player alpha-beta pruning*, Artificial Intelligence 48 (1991).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxNShallowPruning

open MathlibExt.GameTheory MathlibExt.GameTheory.PerfectInfoGame

variable {ι : Type*}

/-- **Two players share at most $S$ at every leaf.** For a real $S$, the condition on a tree that
every leaf payoff $v$ satisfies $v_i + v_j \le S$ for every two players $i \ne j$; for instance the
payoffs are nonnegative and of sum at most $S$. For one player there is no pair and the condition
holds.

Source: introduced here as notation. -/
def PairBound (S : ℝ) : PerfectInfoGame ι → Prop
  | .leaf v => ∀ a b, a ≠ b → v a + v b ≤ S
  | .node _ child => ∀ k, PairBound S (child k)

/-- **The number of leaves of a game tree.** A leaf counts one, and a node the sum over its
children.

Source: introduced here as notation. -/
def leafCount : PerfectInfoGame ι → ℕ
  | .leaf _ => 1
  | .node _ child => ∑ k, leafCount (child k)

/-- **The stopping test of a node.** For a real $S$, a list of bounds, a player $p$ to move and a
value $y$ of $p$: some bound $(i, x)$ of a player $i \ne p$ has $S - x \le y$. Then every vector
with $v_i + v_j \le S$ and $v_p \ge y$ gives $i$ at most $x$.

Source: introduced here as notation; in substance, R. E. Korf, *Multi-player alpha-beta pruning*,
Artificial Intelligence 48 (1991). -/
def Cuts (S : ℝ) (bounds : List (ι × ℝ)) (p : ι) (y : ℝ) : Prop :=
  ∃ b ∈ bounds, b.1 ≠ p ∧ S - b.2 ≤ y

open scoped Classical in
/-- **The scan of the later children of a node.** For a real $S$, a choice of pruning, the bounds of
the node, its player $p$, a best value with its count of evaluated leaves, and the searches of the
later children as functions of their bounds: each child is searched with the bound $(p, y)$,
$y$ the best value of $p$ so far, after the bounds of the node when the pruning is deep. A strictly
better value for $p$ replaces the best one, so ties are broken by the first child; the scan stops
as soon as the best value of $p$ passes the stopping test, and adds the leaves evaluated.

Source: introduced here as notation. -/
noncomputable def scanChildren (S : ℝ) (deep : Bool) (bounds : List (ι × ℝ)) (p : ι) :
    (ι → ℝ) × ℕ → List (List (ι × ℝ) → (ι → ℝ) × ℕ) → (ι → ℝ) × ℕ
  | acc, [] => acc
  | acc, g :: gs =>
    let r := g ((if deep then bounds else []) ++ [(p, acc.1 p)])
    let best := if acc.1 p < r.1 p then r.1 else acc.1
    if Cuts S bounds p (best p) then (best, acc.2 + r.2)
    else scanChildren S deep bounds p (best, acc.2 + r.2) gs

open scoped Classical in
/-- **Max^n search with pruning.** For a real $S$, a choice of pruning, a game tree and a list of
bounds: a leaf returns its payoff vector and one evaluated leaf. A node of the player $p$ searches
its first child, with the bounds of the node when the pruning is deep and with no bound otherwise;
it stops there if the value passes the stopping test, and otherwise scans the later children. The
result is a payoff vector with the number of leaves evaluated.

Source: introduced here as notation; in substance, C. A. Luckhardt and K. B. Irani, *An algorithmic
solution of N-person games*, AAAI 1986, for the search without pruning. -/
noncomputable def search (S : ℝ) (deep : Bool) :
    PerfectInfoGame ι → List (ι × ℝ) → (ι → ℝ) × ℕ
  | .leaf v, _ => (v, 1)
  | .node p (n := n) child, bounds =>
    let r := search S deep (child 0) (if deep then bounds else [])
    if Cuts S bounds p (r.1 p) then r
    else scanChildren S deep bounds p r
      (List.ofFn fun j : Fin n => search S deep (child j.succ))

/-- **Shallow pruning in max^n search.** The search from the root with no bound, each node passing
to its children only its own bound.

Source: introduced here as notation; in substance, R. E. Korf, *Multi-player alpha-beta pruning*,
Artificial Intelligence 48 (1991). -/
noncomputable def shallowSearch (S : ℝ) (t : PerfectInfoGame ι) : (ι → ℝ) × ℕ :=
  search S false t []

/-- **Deep pruning in max^n search.** The search from the root with no bound, each node passing to
its children the bounds of all ancestors with its own.

Source: introduced here as notation; in substance, R. E. Korf, *Multi-player alpha-beta pruning*,
Artificial Intelligence 48 (1991). -/
noncomputable def deepSearch (S : ℝ) (t : PerfectInfoGame ι) : (ι → ℝ) × ℕ :=
  search S true t []

-- The search at a leaf returns its payoff and one evaluated leaf.
@[simp] private theorem search_leaf (S : ℝ) (deep : Bool) (v : ι → ℝ) (bounds : List (ι × ℝ)) :
    search S deep (.leaf v) bounds = (v, 1) := rfl

open scoped Classical in
-- The search at a node, with the later children listed through their indices.
private theorem search_node (S : ℝ) (deep : Bool) (p : ι) {n : ℕ}
    (child : Fin (n + 1) → PerfectInfoGame ι) (bounds : List (ι × ℝ)) :
    search S deep (.node p child) bounds =
      if Cuts S bounds p ((search S deep (child 0) (if deep then bounds else [])).1 p) then
        search S deep (child 0) (if deep then bounds else [])
      else scanChildren S deep bounds p (search S deep (child 0) (if deep then bounds else []))
        ((List.ofFn Fin.succ).map fun k => search S deep (child k)) := by
  rw [search, List.map_ofFn]
  rfl

open scoped Classical in
-- The shallow search at a node: the first child is searched without bounds.
private theorem search_false_node (S : ℝ) (p : ι) {n : ℕ}
    (child : Fin (n + 1) → PerfectInfoGame ι) (bounds : List (ι × ℝ)) :
    search S false (.node p child) bounds =
      if Cuts S bounds p ((search S false (child 0) []).1 p) then search S false (child 0) []
      else scanChildren S false bounds p (search S false (child 0) [])
        ((List.ofFn Fin.succ).map fun k => search S false (child k)) :=
  search_node S false p child bounds

-- Two distinct players share at most `S` at a vector.
private def PairOK (S : ℝ) (v : ι → ℝ) : Prop := ∀ a b, a ≠ b → v a + v b ≤ S

-- The outcome of every profile is a leaf payoff, so it satisfies the pair condition.
private theorem pairOK_outcome {S : ℝ} {t : PerfectInfoGame ι} (h : PairBound S t)
    (σ : Profile t) : PairOK S σ.outcome := by
  induction σ with
  | leaf v => exact h
  | node p child a sub ih => exact ih a (h a)

-- At a node with bounds `bounds`, a result is either the outcome of a backward-induction
-- profile, or a cut: some bound `(i, x)` with the result and some backward-induction outcome at
-- most `x` for `i`.
private def Claim (t : PerfectInfoGame ι) (bounds : List (ι × ℝ)) (r : ι → ℝ) : Prop :=
  ∃ σ : Profile t, σ.IsBackwardInduction ∧
    (σ.outcome = r ∨ ∃ b ∈ bounds, σ.outcome b.1 ≤ b.2 ∧ r b.1 ≤ b.2)

-- The scan of the later children keeps as best value the outcome of a child's
-- backward-induction profile, never decreases it for the mover, and either covers every scanned
-- child or stops at a cut.
private theorem scan_spec {S : ℝ} {p : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoGame ι}
    (bounds : List (ι × ℝ))
    (ih : ∀ k (b : List (ι × ℝ)), Claim (child k) b (search S false (child k) b).1) :
    ∀ (l : List (Fin (n + 1))) (acc : (ι → ℝ) × ℕ),
      (∃ a, ∃ τ : Profile (child a), τ.IsBackwardInduction ∧ τ.outcome = acc.1) →
      let r := scanChildren S false bounds p acc (l.map fun k => search S false (child k))
      (∃ a, ∃ τ : Profile (child a), τ.IsBackwardInduction ∧ τ.outcome = r.1) ∧
        acc.1 p ≤ r.1 p ∧
        ((∀ k ∈ l, ∃ σ : Profile (child k), σ.IsBackwardInduction ∧ σ.outcome p ≤ r.1 p) ∨
          Cuts S bounds p (r.1 p))
  | [], acc, hacc => by
      simp only [List.map_nil, scanChildren, List.not_mem_nil, false_imp_iff, imp_true_iff,
        true_or, and_true, le_refl]
      exact hacc
  | k :: l, acc, hacc => by
      classical
      simp only [List.map_cons, scanChildren, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      set rk := search S false (child k) [(p, acc.1 p)] with hrk
      set best := if acc.1 p < rk.1 p then rk.1 else acc.1 with hbest
      -- the best value after child `k`
      have hb1 : ∃ a, ∃ τ : Profile (child a), τ.IsBackwardInduction ∧ τ.outcome = best := by
        obtain ⟨σ, hσ, hc⟩ := ih k [(p, acc.1 p)]
        by_cases hlt : acc.1 p < rk.1 p
        · rcases hc with hc | ⟨b, hb, -, hb2⟩
          · exact ⟨k, σ, hσ, by rw [hbest, ite_eq_left hlt, hc]⟩
          · simp only [List.mem_singleton] at hb
            subst hb
            exact absurd hlt (not_lt.2 hb2)
        · rw [hbest, ite_eq_right hlt]
          exact hacc
      have hb2 : acc.1 p ≤ best p := by
        rw [hbest]
        split_ifs with h
        · exact h.le
        · exact le_rfl
      have hb3 : ∃ σ : Profile (child k), σ.IsBackwardInduction ∧ σ.outcome p ≤ best p := by
        obtain ⟨σ, hσ, hc⟩ := ih k [(p, acc.1 p)]
        refine ⟨σ, hσ, ?_⟩
        rcases hc with hc | ⟨b, hb, hb1, -⟩
        · rw [hc, hbest]
          split_ifs with h
          · exact le_rfl
          · exact not_lt.1 h
        · simp only [List.mem_singleton] at hb
          subst hb
          exact hb1.trans hb2
      split_ifs with hcut
      · exact ⟨hb1, hb2, Or.inr hcut⟩
      · obtain ⟨h1, h2, h3⟩ := scan_spec bounds ih l (best, acc.2 + rk.2) hb1
        refine ⟨h1, hb2.trans h2, ?_⟩
        rcases h3 with h3 | h3
        · refine Or.inl fun k' hk' => ?_
          rcases List.mem_cons.1 hk' with rfl | hk'
          · obtain ⟨σ, hσ, hle⟩ := hb3
            exact ⟨σ, hσ, hle.trans h2⟩
          · exact h3 k' hk'
        · exact Or.inr h3

-- A node has a backward-induction profile that follows a given backward-induction profile of one
-- child and takes a best child for the mover.
private theorem exists_isBackwardInduction_node {p : ι} {n : ℕ}
    {child : Fin (n + 1) → PerfectInfoGame ι} {a : Fin (n + 1)} {τ : Profile (child a)}
    (hτ : τ.IsBackwardInduction) :
    ∃ σ : Profile (.node p child), σ.IsBackwardInduction ∧ τ.outcome p ≤ σ.outcome p := by
  classical
  have hsub : ∀ k, ∃ σ : Profile (child k), σ.IsBackwardInduction ∧
      (∀ h : k = a, σ.outcome = (h ▸ τ).outcome) := by
    intro k
    by_cases h : k = a
    · subst h
      exact ⟨τ, hτ, fun _ => rfl⟩
    · obtain ⟨σ, hσ⟩ := Profile.exists_isBackwardInduction (child k)
      exact ⟨σ, hσ, fun h' => absurd h' h⟩
  choose sub hsubBI hsubEq using hsub
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun k => (sub k).outcome p)
    Finset.univ_nonempty
  refine ⟨.node p child c sub, .node (fun k => hc k (Finset.mem_univ k)) hsubBI, ?_⟩
  have := hc a (Finset.mem_univ a)
  rw [hsubEq a rfl] at this
  exact this

-- A node has a backward-induction profile with a given outcome of one child when every child
-- has a backward-induction profile giving the mover no more.
private theorem exists_isBackwardInduction_node_eq {p : ι} {n : ℕ}
    {child : Fin (n + 1) → PerfectInfoGame ι} {a : Fin (n + 1)} {τ : Profile (child a)}
    (hτ : τ.IsBackwardInduction)
    (hcov : ∀ k, ∃ σ : Profile (child k), σ.IsBackwardInduction ∧ σ.outcome p ≤ τ.outcome p) :
    ∃ σ : Profile (.node p child), σ.IsBackwardInduction ∧ σ.outcome = τ.outcome := by
  classical
  have hsub : ∀ k, ∃ σ : Profile (child k), σ.IsBackwardInduction ∧
      σ.outcome p ≤ τ.outcome p ∧ (∀ h : k = a, σ.outcome = (h ▸ τ).outcome) := by
    intro k
    by_cases h : k = a
    · subst h
      exact ⟨τ, hτ, le_rfl, fun _ => rfl⟩
    · obtain ⟨σ, hσ, hle⟩ := hcov k
      exact ⟨σ, hσ, hle, fun h' => absurd h' h⟩
  choose sub hsubBI hsubLe hsubEq using hsub
  refine ⟨.node p child a sub, .node (fun k => ?_) hsubBI, hsubEq a rfl⟩
  rw [hsubEq a rfl]
  exact hsubLe k

-- A cut at a node: its best value is the outcome of a child's backward-induction profile and
-- passes a bound of another player, so the claim holds with that bound.
private theorem claim_of_cuts {S : ℝ} {p : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoGame ι}
    (hS : PairBound S (.node p child)) {bounds : List (ι × ℝ)} {r : ι → ℝ} {a : Fin (n + 1)}
    {τ : Profile (child a)} (hτ : τ.IsBackwardInduction) (hr : τ.outcome = r)
    (hcut : Cuts S bounds p (r p)) : Claim (.node p child) bounds r := by
  obtain ⟨b, hb, hbp, hbx⟩ := hcut
  obtain ⟨σ, hσ, hle⟩ := exists_isBackwardInduction_node (p := p) hτ
  refine ⟨σ, hσ, Or.inr ⟨b, hb, ?_, ?_⟩⟩
  · have := pairOK_outcome hS σ b.1 p hbp
    rw [hr] at hle
    linarith
  · have := pairOK_outcome ((show ∀ k, PairBound S (child k) from hS) a) τ b.1 p hbp
    rw [hr] at this
    linarith

-- The claim holds for the shallow search of every tree with every list of bounds.
private theorem claim_search {S : ℝ} : ∀ (t : PerfectInfoGame ι), PairBound S t →
    ∀ bounds : List (ι × ℝ), Claim t bounds (search S false t bounds).1
  | .leaf v, _, _ => ⟨.leaf v, .leaf v, Or.inl rfl⟩
  | .node p (n := n) child, hS, bounds => by
      have hS' : ∀ k, PairBound S (child k) := hS
      have ih : ∀ k (b : List (ι × ℝ)), Claim (child k) b (search S false (child k) b).1 :=
        fun k b => claim_search (child k) (hS' k) b
      obtain ⟨τ0, hτ0, h0⟩ := ih 0 []
      have h0' : τ0.outcome = (search S false (child 0) []).1 := by
        rcases h0 with h0 | ⟨b, hb, -⟩
        · exact h0
        · exact absurd hb List.not_mem_nil
      rw [search_false_node]
      by_cases hcut : Cuts S bounds p ((search S false (child 0) []).1 p)
      · rw [ite_eq_left hcut]
        exact claim_of_cuts hS hτ0 h0' hcut
      · rw [ite_eq_right hcut]
        obtain ⟨⟨a, τ, hτ, hτr⟩, hle, hcov | hcut'⟩ :=
          scan_spec bounds ih (List.ofFn Fin.succ) _ ⟨0, τ0, hτ0, h0'⟩
        · obtain ⟨σ, hσ, hσr⟩ := exists_isBackwardInduction_node_eq (p := p) hτ (by
            intro k
            rw [hτr]
            refine Fin.cases ?_ (fun j => ?_) k
            · exact ⟨τ0, hτ0, h0' ▸ hle⟩
            · exact hcov j.succ (List.mem_ofFn.2 ⟨j, rfl⟩))
          exact ⟨σ, hσ, Or.inl (hσr.trans hτr)⟩
        · exact claim_of_cuts hS hτ hτr hcut'

/-- **When $v_i + v_j \le S$ for every leaf and every two players $i \ne j$, for instance
nonnegative payoffs of sum at most $S$, shallow pruning returns the outcome of a
backward-induction profile.** For every game tree with this condition, the vector returned by
shallow pruning in max^n search is the outcome of a backward-induction profile, with any ties. For
one player nothing is cut and the search is plain.

Source: in substance, R. E. Korf, *Multi-player alpha-beta pruning*, Artificial Intelligence 48
(1991); C. A. Luckhardt and K. B. Irani, *An algorithmic solution of N-person games*,
AAAI 1986. -/
theorem exists_isBackwardInduction_shallowSearch {S : ℝ} {t : PerfectInfoGame ι}
    (hS : PairBound S t) :
    ∃ σ : Profile t, σ.IsBackwardInduction ∧ σ.outcome = (shallowSearch S t).1 := by
  obtain ⟨σ, hσ, h⟩ := claim_search t hS []
  rcases h with h | ⟨b, hb, -⟩
  · exact ⟨σ, hσ, h⟩
  · exact absurd hb List.not_mem_nil

/-- **When $v_i + v_j \le S$ for every leaf and every two players $i \ne j$, for instance
nonnegative payoffs of sum at most $S$, shallow pruning returns the outcome of a subgame-perfect
profile.** For every game tree with this condition, the vector returned by shallow pruning in max^n
search is the outcome of a subgame-perfect profile, with any ties: a backward-induction profile is
subgame perfect.

Source: in substance, R. E. Korf, *Multi-player alpha-beta pruning*, Artificial Intelligence 48
(1991). -/
theorem exists_isSubgamePerfect_shallowSearch {S : ℝ} {t : PerfectInfoGame ι}
    (hS : PairBound S t) :
    ∃ σ : Profile t, σ.IsSubgamePerfect ∧ σ.outcome = (shallowSearch S t).1 := by
  obtain ⟨σ, hσ, h⟩ := exists_isBackwardInduction_shallowSearch hS
  exact ⟨σ, hσ.isSubgamePerfect, h⟩

-- The scan of the later children evaluates at most their leaves.
private theorem scan_count_le {S : ℝ} {deep : Bool} {bounds : List (ι × ℝ)} {p : ι} {n : ℕ}
    {child : Fin (n + 1) → PerfectInfoGame ι}
    (ih : ∀ k (b : List (ι × ℝ)), (search S deep (child k) b).2 ≤ leafCount (child k)) :
    ∀ (l : List (Fin (n + 1))) (acc : (ι → ℝ) × ℕ),
      (scanChildren S deep bounds p acc (l.map fun k => search S deep (child k))).2 ≤
        acc.2 + (l.map fun k => leafCount (child k)).sum
  | [], acc => by simp [scanChildren]
  | k :: l, acc => by
      rw [List.map_cons, scanChildren, List.map_cons, List.sum_cons]
      generalize (if deep then bounds else []) ++ [(p, acc.1 p)] = B
      have hk := ih k B
      have hl := scan_count_le (bounds := bounds) (p := p) ih l
      generalize (if acc.1 p < (search S deep (child k) B).1 p then (search S deep (child k) B).1
        else acc.1) = best
      by_cases hc : Cuts S bounds p (best p)
      · rw [ite_eq_left hc]
        dsimp only
        omega
      · rw [ite_eq_right hc]
        refine (hl _).trans ?_
        dsimp only
        omega

/-- **Max^n search with pruning evaluates at most every leaf once.** For every real $S$, choice of
pruning, game tree and list of bounds, the number of leaves evaluated by the search is at most the
number of leaves of the tree.

Source: derived here. -/
theorem search_count_le (S : ℝ) (deep : Bool) :
    ∀ (t : PerfectInfoGame ι) (bounds : List (ι × ℝ)), (search S deep t bounds).2 ≤ leafCount t
  | .leaf _, _ => le_rfl
  | .node p (n := n) child, bounds => by
      have ih : ∀ k (b : List (ι × ℝ)), (search S deep (child k) b).2 ≤ leafCount (child k) :=
        fun k b => search_count_le S deep (child k) b
      have hsum : leafCount (.node p child) =
          leafCount (child 0) + ((List.ofFn (Fin.succ : Fin n → Fin (n + 1))).map
            fun k => leafCount (child k)).sum := by
        simp only [leafCount, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ, Function.comp_def]
      rw [hsum, search_node]
      have h0 := ih 0 (if deep then bounds else [])
      by_cases hc : Cuts S bounds p ((search S deep (child 0) (if deep then bounds else [])).1 p)
      · rw [ite_eq_left hc]
        omega
      · rw [ite_eq_right hc]
        have := scan_count_le (bounds := bounds) (p := p) ih (List.ofFn Fin.succ)
          (search S deep (child 0) (if deep then bounds else []))
        omega

/-- **A tree on which deep pruning fails.** Three players $0$, $1$, $2$; player $0$ chooses between
the leaf $(6, 1, 2)$ and a node of player $1$, who chooses between a node of player $2$, over the
leaves $(0, 5, 4)$ and $(1, 0, 5)$, and the leaf $(7, 2, 0)$. No player has the same payoff at two
leaves.

Source: derived here. -/
noncomputable def counterTree : PerfectInfoGame (Fin 3) :=
  .node 0 ![.leaf ![6, 1, 2],
    .node 1 ![.node 2 ![.leaf ![0, 5, 4], .leaf ![1, 0, 5]], .leaf ![7, 2, 0]]]

/-- **In the tree of the counterexample, two players share at most $10$ at every leaf.**

Source: derived here. -/
theorem pairBound_counterTree : PairBound 10 counterTree := by
  norm_num [counterTree, PairBound, Fin.forall_fin_succ]

-- A backward-induction profile of a node with two children whose backward-induction outcomes are
-- determined takes the child better for the mover.
private theorem outcome_two {p : ι} {child : Fin 2 → PerfectInfoGame ι} {u w : ι → ℝ}
    (h0 : ∀ τ : Profile (child 0), τ.IsBackwardInduction → τ.outcome = u)
    (h1 : ∀ τ : Profile (child 1), τ.IsBackwardInduction → τ.outcome = w)
    {σ : Profile (.node p child)} (hσ : σ.IsBackwardInduction) :
    (u p < w p → σ.outcome = w) ∧ (w p < u p → σ.outcome = u) := by
  cases hσ with
  | node hopt hsub =>
    rename_i a sub
    have e0 := h0 _ (hsub 0)
    have e1 := h1 _ (hsub 1)
    have o0 := hopt 0
    have o1 := hopt 1
    simp only [Profile.outcome]
    fin_cases a
    · simp only [Fin.zero_eta] at o0 o1 ⊢
      rw [e0] at o1 ⊢
      rw [e1] at o1
      exact ⟨fun h => absurd o1 (not_le.2 h), fun _ => rfl⟩
    · simp only [Fin.mk_one] at o0 o1 ⊢
      rw [e1] at o0 ⊢
      rw [e0] at o0
      exact ⟨fun _ => rfl, fun h => absurd o0 (not_le.2 h)⟩

/-- **Deep pruning, passing the bounds of all ancestors, can return a vector different from
the outcome of every backward-induction profile.** On the tree of the counterexample, where two
players share at most $10$ at every leaf, deep pruning with $S = 10$ returns $(6, 1, 2)$, shallow
pruning returns $(7, 2, 0)$, and every backward-induction profile has the outcome $(7, 2, 0)$. The
node of player $2$ stops after $(0, 5, 4)$ by the bound $6$ of player $0$; player $1$ then prefers
$(0, 5, 4)$ to $(7, 2, 0)$, and player $0$ keeps $(6, 1, 2)$.

Source: in substance, R. E. Korf, *Multi-player alpha-beta pruning*, Artificial Intelligence 48
(1991). -/
theorem deepSearch_counterTree :
    (deepSearch 10 counterTree).1 = ![6, 1, 2] ∧ (shallowSearch 10 counterTree).1 = ![7, 2, 0] ∧
      ∀ σ : Profile counterTree, σ.IsBackwardInduction → σ.outcome = ![7, 2, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [deepSearch, counterTree, search_node, scanChildren, Cuts]
    norm_num
  · simp [shallowSearch, counterTree, search_node, scanChildren, Cuts]
    norm_num
  · intro σ hσ
    have hl : ∀ (v : Fin 3 → ℝ) (τ : Profile (PerfectInfoGame.leaf v)), τ.IsBackwardInduction →
        τ.outcome = v := by
      intro v τ _
      cases τ
      rfl
    have h2 : ∀ τ : Profile (PerfectInfoGame.node 2 ![.leaf ![0, 5, 4], .leaf ![1, 0, 5]]),
        τ.IsBackwardInduction → τ.outcome = ![1, 0, 5] :=
      fun τ hτ => (outcome_two (hl _) (hl _) hτ).1 (by norm_num)
    have h1 : ∀ τ : Profile (PerfectInfoGame.node 1
        ![.node 2 ![.leaf ![0, 5, 4], .leaf ![1, 0, 5]], .leaf ![7, 2, 0]]),
        τ.IsBackwardInduction → τ.outcome = ![7, 2, 0] :=
      fun τ hτ => (outcome_two h2 (hl _) hτ).1 (by norm_num)
    exact (outcome_two (hl _) h1 hσ).1 (by norm_num)

end Cslib.Algorithms.Lean.MaxNShallowPruning
