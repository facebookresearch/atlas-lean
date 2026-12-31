/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import CSLibExt.Algorithms.Lean.GameTree.KnuthMoore
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.WithBotTop

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shallow pruning, deep pruning, and the worst case

`alphaBeta` hands a child the whole window, including bounds that ancestors several levels up
generated, and those inherited bounds are what make deep cutoffs possible. `alphaBetaShallow`
hands a child only the bound its parent has established among the parent's own children so far.
A node can therefore still cut off, because it knows what its parent needs, but a grandparent's
bound has been forgotten by the time the search reaches the grandchildren. Nipkow's chapter notes
say that Hughes's derivation ends up with shallow pruning only, Knuth and Moore's `F1` rather than
the real alpha-beta pruning `F2`, and record how often that mistake has been made. This file defines
the one-bound search itself; it doesn't formalize Hughes's derivation or claim that the definition
below is a transcription of `F1`. The definition and the theorems here are derived in this library,
and the book states none of them.

The search runs on the same `GameTree`, with the same `Bool` player (`true` for the maximizer) and
the same `TimeM` cost of one unit per leaf evaluated, so the comparison with deep search needs no
second cost model. Its single argument is the parent's bound: an upper bound for the maximizer, a
lower bound for the minimizer. The scan returns its accumulator rather than that bound, so a result
outside the bound is still useful, much as in fail-soft search.

* `alphaBetaShallow_true_fishburn` and its dual: shallow pruning is correct in Fishburn's sense,
  with the missing end of the window taken to be the trivial bound. That statement is the honest
  one, since the function really has no other bound to be correct with respect to.
  `alphaBetaShallow_true_top` gives the minimax value at the top level.
* `alphaBeta_true_time_le_alphaBetaShallow` and its dual: deep search never evaluates more leaves
  than shallow search, and the fail-soft versions follow because fail-soft and fail-hard evaluate
  the same number of leaves. `alphaBetaShallow_time_le` bounds shallow search by the leaves of
  the tree; the tests exhibit trees where its cutoffs evaluate strictly fewer.
* `shallowGapTree_gap`: the gap isn't bounded by a constant. On a family with minimax value `y`,
  deep search evaluates two leaves however large the tree grows, while shallow search evaluates
  every leaf.
* `exists_uniform_alphaBeta_true_time_eq_pow` and its dual: the leaf bound is exact in the worst
  case. For every branching factor $k \ge 1$ and depth there's a uniform tree with interior
  minimax value on which deep fail-hard, deep fail-soft and shallow search all evaluate all
  `k ^ d` leaves, so pruning depends on the order in which moves happen to be considered.

## Scope

Counts here are leaves evaluated, as everywhere in this development; empty inner nodes cost
nothing, so nothing here says which positions a search examines. Hughes's derivation itself isn't
formalized, and neither is the quantitative analysis of random trees that the chapter notes credit
to Pearl. The worst-case trees use extended integers, since a family for every branching factor
and depth needs that many distinct interior values.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, Chapter Notes, p. 340)][nipkow2025functional]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

/-- Linear-order case analysis, as in `FailSoft`: once the induction hypotheses and the cutoff case
are in context, nothing is left in most cases but order reasoning. -/
local macro "order_grind" : tactic =>
  `(tactic| grind [lt_of_le_of_ne, le_antisymm, lt_trichotomy])

variable {α : Type u} [LinearOrder α] [BoundedOrder α]

/-! ## The one-bound search -/

mutual
/-- **Shallow alpha-beta pruning.** Let values lie in a bounded linear order, let $p$ be the player
to move, and let $c$ be the one bound the parent has established: an upper bound when $p$ is the
maximizer, a lower bound when $p$ is the minimizer. Shallow pruning returns the value of a leaf at
a cost of one unit, and on an inner node runs the shallow scan of its children with the accumulator
starting at $\bot$ for the maximizer and at $\top$ for the minimizer. Nothing from higher in the
tree survives into that accumulator, which is the whole difference from `alphaBeta`. Derived here:
the chapter notes name shallow pruning but don't define a search. -/
def alphaBetaShallow : Bool → α → GameTree α → TimeM ℕ α
  | _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | true, b, .node ts => alphaBetaShallowList true b ⊥ ts
  | false, a, .node ts => alphaBetaShallowList false a ⊤ ts

/-- **Shallow scan of the children.** Given the player $p$ to move, the parent's bound $c$, an
accumulator $m$ holding the best value seen among the children so far, and a list of game trees
over a bounded linear order, the scan searches each child for the other player with $m$ as its only
bound. The maximizer replaces $m$ by $\max(m, v)$, where $v$ is the child's returned value, and
stops as soon as $c \le m$; the minimizer replaces $m$ by $\min(m, v)$ and stops as soon as
$m \le c$. Either way the scan returns the accumulator itself, $m$ for an empty list. The bound $c$
is used for the cutoff test and passed no further down. -/
def alphaBetaShallowList : Bool → α → α → List (GameTree α) → TimeM ℕ α
  | _, _, m, [] => pure m
  | true, b, m, t :: ts => do
      let v ← alphaBetaShallow false m t
      let m' := max m v
      if b ≤ m' then pure m' else alphaBetaShallowList true b m' ts
  | false, a, m, t :: ts => do
      let v ← alphaBetaShallow true m t
      let m' := min m v
      if m' ≤ a then pure m' else alphaBetaShallowList false a m' ts
end

/-- **The maximizer's shallow scan never goes below its accumulator.** For all values $b$ and $m$
in a bounded linear order and every list of game trees, the shallow scan for the maximizer with
bound $b$ and accumulator $m$ returns at least $m$, with no assumption relating them. -/
theorem le_alphaBetaShallowList_true (b m : α) :
    ∀ ts : List (GameTree α), m ≤ (alphaBetaShallowList true b m ts).ret
  | [] => le_refl m
  | t :: ts => by
      simp only [alphaBetaShallowList, TimeM.ret_bind]
      split_ifs
      · exact le_max_left _ _
      · exact (le_max_left m _).trans (le_alphaBetaShallowList_true b _ ts)

/-- **The minimizer's shallow scan never goes above its accumulator.** For all values $a$ and $m$
in a bounded linear order and every list of game trees, the shallow scan for the minimizer with
bound $a$ and accumulator $m$ returns at most $m$. -/
theorem alphaBetaShallowList_false_le (a m : α) :
    ∀ ts : List (GameTree α), (alphaBetaShallowList false a m ts).ret ≤ m
  | [] => le_refl m
  | t :: ts => by
      simp only [alphaBetaShallowList, TimeM.ret_bind]
      split_ifs
      · exact min_le_left _ _
      · exact (alphaBetaShallowList_false_le a _ ts).trans (min_le_left m _)

mutual
/-- **Shallow pruning evaluates at most as many leaves as the tree has.** For either player $p$,
every bound $c$ in a bounded linear order, and every game tree $t$,
`(alphaBetaShallow p c t).time ≤ leaves t`, with no assumption on the bound. -/
theorem alphaBetaShallow_time_le : ∀ (p : Bool) (c : α) (t : GameTree α),
    (alphaBetaShallow p c t).time ≤ leaves t
  | _, _, .leaf x => by simp [alphaBetaShallow, leaves]
  | true, b, .node ts => by
      simp only [alphaBetaShallow, leaves]; exact alphaBetaShallowList_time_le true b ⊥ ts
  | false, a, .node ts => by
      simp only [alphaBetaShallow, leaves]; exact alphaBetaShallowList_time_le false a ⊤ ts

/-- **Cost of the shallow scan.** For either player $p$, all values $c$ and $m$ in a bounded linear
order, and every list $ts$ of game trees, the shallow scan of $ts$ evaluates at most as many leaves
as the trees in $ts$ have in total. -/
theorem alphaBetaShallowList_time_le : ∀ (p : Bool) (c m : α) (ts : List (GameTree α)),
    (alphaBetaShallowList p c m ts).time ≤ leavesList ts
  | _, _, _, [] => by simp [alphaBetaShallowList, leavesList]
  | true, b, m, t :: ts => by
      have h1 := alphaBetaShallow_time_le false m t
      have h2 := alphaBetaShallowList_time_le true b
        (max m (alphaBetaShallow false m t).ret) ts
      simp only [alphaBetaShallowList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
  | false, a, m, t :: ts => by
      have h1 := alphaBetaShallow_time_le true m t
      have h2 := alphaBetaShallowList_time_le false a
        (min m (alphaBetaShallow true m t).ret) ts
      simp only [alphaBetaShallowList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
end

/-! ## Correctness -/

mutual
/-- **Shallow pruning for the maximizer is correct in Fishburn's sense.** Let $t$ be a game tree
over a bounded linear order, and let $\bot < b$. The value shallow pruning returns for $t$ with the
maximizer to move and bound $b$ satisfies Fishburn's relation for the minimax value of $t$ and the
window $[\bot, b]$: it's exact below $b$, and at or above $b$ it's a lower bound for the minimax
value. Asking for a statement about a lower end higher than $\bot$ would be asking the function to
be deep search. -/
theorem alphaBetaShallow_true_fishburn : ∀ {b : α} (t : GameTree α), ⊥ < b →
    Fishburn ⊥ b (minimax true t) (alphaBetaShallow true b t).ret
  | _, .leaf x, _ => by simp [alphaBetaShallow, minimax, Fishburn]
  | b, .node ts, h => by
      simp only [alphaBetaShallow, minimax]
      exact alphaBetaShallowList_true_fishburn ts h

/-- **Shallow pruning for the minimizer is correct in Fishburn's sense.** Let $t$ be a game tree
over a bounded linear order, and let $a < \top$. The value shallow pruning returns for $t$ with the
minimizer to move and bound $a$ satisfies Fishburn's relation for the minimax value of $t$ and the
window $[a, \top]$. -/
theorem alphaBetaShallow_false_fishburn : ∀ {a : α} (t : GameTree α), a < ⊤ →
    Fishburn a ⊤ (minimax false t) (alphaBetaShallow false a t).ret
  | _, .leaf x, _ => by simp [alphaBetaShallow, minimax, Fishburn]
  | a, .node ts, h => by
      simp only [alphaBetaShallow, minimax]
      exact alphaBetaShallowList_false_fishburn ts h

/-- **Correctness of the maximizer's shallow scan.** Let $ts$ be a list of game trees over a bounded
linear order, and let $m < b$. The shallow scan of $ts$ for the maximizer with bound $b$ and
accumulator $m$ satisfies Fishburn's relation for `minimaxList true ts` and the window $[m, b]$, in
which the accumulator has taken over the role of the lower end. -/
theorem alphaBetaShallowList_true_fishburn {b m : α} :
    ∀ (ts : List (GameTree α)), m < b →
      Fishburn m b (minimaxList true ts) (alphaBetaShallowList true b m ts).ret
  | [], h => by
      simp only [alphaBetaShallowList, minimaxList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBetaShallow_false_fishburn t (h.trans_le le_top)
      simp only [alphaBetaShallowList, minimaxList, TimeM.ret_bind]
      by_cases hstop : b ≤ max m (alphaBetaShallow false m t).ret
      · rw [ite_eq_left hstop]; unfold Fishburn at *; order_grind
      · rw [ite_eq_right hstop]
        have hts := alphaBetaShallowList_true_fishburn (b := b)
          (m := max m (alphaBetaShallow false m t).ret) ts (lt_of_not_ge hstop)
        have hge := le_alphaBetaShallowList_true b (max m (alphaBetaShallow false m t).ret) ts
        unfold Fishburn at *; order_grind

/-- **Correctness of the minimizer's shallow scan.** Let $ts$ be a list of game trees over a bounded
linear order, and let $a < m$. The shallow scan of $ts$ for the minimizer with bound $a$ and
accumulator $m$ satisfies Fishburn's relation for `minimaxList false ts` and the window $[a, m]$. -/
theorem alphaBetaShallowList_false_fishburn {a m : α} :
    ∀ (ts : List (GameTree α)), a < m →
      Fishburn a m (minimaxList false ts) (alphaBetaShallowList false a m ts).ret
  | [], h => by
      simp only [alphaBetaShallowList, minimaxList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBetaShallow_true_fishburn t (bot_le.trans_lt h)
      simp only [alphaBetaShallowList, minimaxList, TimeM.ret_bind]
      by_cases hstop : min m (alphaBetaShallow true m t).ret ≤ a
      · rw [ite_eq_left hstop]; unfold Fishburn at *; order_grind
      · rw [ite_eq_right hstop]
        have hts := alphaBetaShallowList_false_fishburn (a := a)
          (m := min m (alphaBetaShallow true m t).ret) ts (lt_of_not_ge hstop)
        have hle := alphaBetaShallowList_false_le a (min m (alphaBetaShallow true m t).ret) ts
        unfold Fishburn at *; order_grind
end

/-- In a bounded linear order whose ends don't separate, every two values are equal. -/
private theorem eq_of_not_bot_lt_top (h : ¬(⊥ : α) < ⊤) (x y : α) : x = y := by
  have hle : (⊤ : α) ≤ ⊥ := le_of_not_gt h
  exact le_antisymm (le_top.trans (hle.trans bot_le)) (le_top.trans (hle.trans bot_le))

/-- **Shallow pruning at the top level returns the minimax value.** Over a bounded linear order,
`(alphaBetaShallow true ⊤ t).ret = minimax true t`, the degenerate order with $\bot = \top$
included. The one-bound search computes the right answer; it only does more work getting there. -/
theorem alphaBetaShallow_true_top (t : GameTree α) :
    (alphaBetaShallow true ⊤ t).ret = minimax true t := by
  by_cases h : (⊥ : α) < ⊤
  · exact Fishburn.eq_of_le_of_le bot_le le_top (alphaBetaShallow_true_fishburn t h)
  · exact eq_of_not_bot_lt_top h _ _

/-- **Shallow pruning for the minimizer at the top level.** Over a bounded linear order,
`(alphaBetaShallow false ⊥ t).ret = minimax false t`. -/
theorem alphaBetaShallow_false_bot (t : GameTree α) :
    (alphaBetaShallow false ⊥ t).ret = minimax false t := by
  by_cases h : (⊥ : α) < ⊤
  · exact Fishburn.eq_of_le_of_le bot_le le_top (alphaBetaShallow_false_fishburn t h)
  · exact eq_of_not_bot_lt_top h _ _

/-! ## Deep search never does more work

The comparison is more general than the top level needs, because the induction needs it that way:
the deep window may be any nonempty window inside the single bound shallow search was given. While
both scans keep going, the bound shallow search has established for itself never overtakes the
corresponding end of the deep window. That invariant is exactly the information shallow search
threw away, stated as an inequality. -/

mutual
/-- **Deep search for the maximizer evaluates no more leaves than shallow search.** Let $t$ be a
game tree over a bounded linear order, let $a < b$, and let $b \le b'$, so the shallow bound is no
tighter than the top of the deep window. Then
`(alphaBeta true a b t).time ≤ (alphaBetaShallow true b' t).time`. The window has to be nonempty,
since the argument reads both searches' Fishburn statements to see that a shallow scan can't stop
where a deep one keeps going. -/
theorem alphaBeta_true_time_le_alphaBetaShallow : ∀ {a b b' : α} (t : GameTree α), a < b →
    b ≤ b' → (alphaBeta true a b t).time ≤ (alphaBetaShallow true b' t).time
  | _, _, _, .leaf x, _, _ => by simp [alphaBeta, alphaBetaShallow]
  | a, b, b', .node ts, h, hb => by
      simp only [alphaBeta, alphaBetaShallow]
      exact alphaBetaList_true_time_le_alphaBetaShallowList ts h hb bot_le

/-- **Deep search for the minimizer evaluates no more leaves than shallow search.** Let $t$ be a
game tree over a bounded linear order, let $a < b$, and let $a' \le a$. Then
`(alphaBeta false a b t).time ≤ (alphaBetaShallow false a' t).time`. -/
theorem alphaBeta_false_time_le_alphaBetaShallow : ∀ {a b a' : α} (t : GameTree α), a < b →
    a' ≤ a → (alphaBeta false a b t).time ≤ (alphaBetaShallow false a' t).time
  | _, _, _, .leaf x, _, _ => by simp [alphaBeta, alphaBetaShallow]
  | a, b, a', .node ts, h, ha => by
      simp only [alphaBeta, alphaBetaShallow]
      exact alphaBetaList_false_time_le_alphaBetaShallowList ts h ha le_top

/-- **The maximizer's deep scan evaluates no more leaves than the shallow scan.** Let $ts$ be a list
of game trees over a bounded linear order, let $a < b$ with $b \le b'$, and let the shallow
accumulator satisfy $m \le a$, so shallow search knows no more than deep search does. Then the deep
scan of $ts$ with window $[a, b]$ evaluates at most as many leaves as the shallow scan with bound
$b'$ and accumulator $m$. -/
theorem alphaBetaList_true_time_le_alphaBetaShallowList {a b b' m : α} :
    ∀ (ts : List (GameTree α)), a < b → b ≤ b' → m ≤ a →
      (alphaBetaList true a b ts).time ≤ (alphaBetaShallowList true b' m ts).time
  | [], _, _, _ => by simp [alphaBetaList, alphaBetaShallowList]
  | t :: ts, h, hb, hm => by
      have hchild := alphaBeta_false_time_le_alphaBetaShallow t h hm
      have hdeep := alphaBeta_fishburn false t h
      have hshallow := alphaBetaShallow_false_fishburn t (hm.trans_lt (h.trans_le le_top))
      simp only [alphaBetaList, alphaBetaShallowList, TimeM.time_bind]
      by_cases hstop : b ≤ max a (alphaBeta false a b t).ret
      · rw [ite_eq_left hstop]
        simp only [TimeM.time_pure]
        split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
      · have hrs : (alphaBetaShallow false m t).ret ≤ max a (alphaBeta false a b t).ret := by
          unfold Fishburn at hdeep hshallow; order_grind
        have hm' : max m (alphaBetaShallow false m t).ret ≤ max a (alphaBeta false a b t).ret :=
          max_le (hm.trans (le_max_left _ _)) hrs
        rw [ite_eq_right hstop,
          ite_eq_right (by order_grind : ¬ b' ≤ max m (alphaBetaShallow false m t).ret)]
        exact Nat.add_le_add hchild
          (alphaBetaList_true_time_le_alphaBetaShallowList ts (lt_of_not_ge hstop) hb hm')

/-- **The minimizer's deep scan evaluates no more leaves than the shallow scan.** Let $ts$ be a list
of game trees over a bounded linear order, let $a < b$ with $a' \le a$, and let $b \le m$. Then the
deep scan of $ts$ with window $[a, b]$ evaluates at most as many leaves as the shallow scan with
bound $a'$ and accumulator $m$. -/
theorem alphaBetaList_false_time_le_alphaBetaShallowList {a b a' m : α} :
    ∀ (ts : List (GameTree α)), a < b → a' ≤ a → b ≤ m →
      (alphaBetaList false a b ts).time ≤ (alphaBetaShallowList false a' m ts).time
  | [], _, _, _ => by simp [alphaBetaList, alphaBetaShallowList]
  | t :: ts, h, ha, hm => by
      have hchild := alphaBeta_true_time_le_alphaBetaShallow t h hm
      have hdeep := alphaBeta_fishburn true t h
      have hshallow := alphaBetaShallow_true_fishburn t (bot_le.trans_lt (h.trans_le hm))
      simp only [alphaBetaList, alphaBetaShallowList, TimeM.time_bind]
      by_cases hstop : min b (alphaBeta true a b t).ret ≤ a
      · rw [ite_eq_left hstop]
        simp only [TimeM.time_pure]
        split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
      · have hrs : min b (alphaBeta true a b t).ret ≤ (alphaBetaShallow true m t).ret := by
          unfold Fishburn at hdeep hshallow; order_grind
        have hm' : min b (alphaBeta true a b t).ret ≤ min m (alphaBetaShallow true m t).ret :=
          le_min ((min_le_left _ _).trans hm) hrs
        rw [ite_eq_right hstop,
          ite_eq_right (by order_grind : ¬ min m (alphaBetaShallow true m t).ret ≤ a')]
        exact Nat.add_le_add hchild
          (alphaBetaList_false_time_le_alphaBetaShallowList ts (lt_of_not_ge hstop) ha hm')
end

/-- **Fail-soft deep search for the maximizer also prunes at least as much as shallow search.** With
$a < b \le b'$ over a bounded linear order,
`(alphaBetaSoft true a b t).time ≤ (alphaBetaShallow true b' t).time`, since fail-soft and
fail-hard search evaluate the same number of leaves on a nonempty window. -/
theorem alphaBetaSoft_true_time_le_alphaBetaShallow {a b b' : α} (t : GameTree α) (h : a < b)
    (hb : b ≤ b') : (alphaBetaSoft true a b t).time ≤ (alphaBetaShallow true b' t).time := by
  rw [alphaBetaSoft_time_eq_alphaBeta true t h]
  exact alphaBeta_true_time_le_alphaBetaShallow t h hb

/-- **Fail-soft deep search for the minimizer also prunes at least as much as shallow search.** With
$a' \le a < b$ over a bounded linear order,
`(alphaBetaSoft false a b t).time ≤ (alphaBetaShallow false a' t).time`. -/
theorem alphaBetaSoft_false_time_le_alphaBetaShallow {a b a' : α} (t : GameTree α) (h : a < b)
    (ha : a' ≤ a) : (alphaBetaSoft false a b t).time ≤ (alphaBetaShallow false a' t).time := by
  rw [alphaBetaSoft_time_eq_alphaBeta false t h]
  exact alphaBeta_false_time_le_alphaBetaShallow t h ha

/-! ## The gap is unbounded -/

/-- **A tree where the forgotten bound was the only one that mattered.** In `shallowGapTree x y k`
the root's first child establishes $y$. Deep search carries that bound down the chain of single
moves in the second child, and the leaf $x$ at the bottom cuts off everything after it. Shallow
search passes $y$ to the second child, but that child passes only its own accumulator $\top$
further down, and the next passes $\bot$, so by the time the search reaches the bottom node there's
no bound left. The tree has $k + 2$ leaves and, when $x \le y$, minimax value $y$. -/
def shallowGapTree (x y : α) (k : ℕ) : GameTree α :=
  .node [.node [.leaf y],
    .node [.node [.node (.leaf x :: List.replicate k (.leaf y))]]]

omit [LinearOrder α] [BoundedOrder α] in
private theorem leavesList_replicate_leaf (y : α) :
    ∀ k : ℕ, leavesList (List.replicate k (.leaf y)) = k
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ]
      simp [leavesList, leaves, leavesList_replicate_leaf y k]
      omega

omit [LinearOrder α] [BoundedOrder α] in
/-- **Leaves of the gap tree.** `leaves (shallowGapTree x y k) = k + 2`, so the shallow count below
really is every leaf rather than a large share of them. -/
theorem leaves_shallowGapTree (x y : α) (k : ℕ) : leaves (shallowGapTree x y k) = k + 2 := by
  simp [shallowGapTree, leaves, leavesList, leavesList_replicate_leaf]
  omega

/-- The minimizer's shallow scan over repeated leaves no better than its accumulator examines all
of them and keeps the accumulator. -/
private theorem alphaBetaShallowList_false_replicate_leaf {a m y : α} (ham : a < m) (hmy : m ≤ y) :
    ∀ k : ℕ, (alphaBetaShallowList false a m (List.replicate k (.leaf y))).ret = m ∧
      (alphaBetaShallowList false a m (List.replicate k (.leaf y))).time = k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      have ih := alphaBetaShallowList_false_replicate_leaf ham hmy (k := k)
      rw [List.replicate_succ]
      simp only [alphaBetaShallowList, alphaBetaShallow, TimeM.ret_bind, TimeM.time_bind,
        TimeM.ret_pure, TimeM.time_tick, TimeM.time_pure, min_eq_left hmy,
        ite_eq_right (not_le.mpr ham), ih.1, ih.2]
      exact ⟨trivial, by omega⟩

/-- **Deep search evaluates two leaves of the gap tree.** With $x \le y < \top$ in a bounded linear
order, `(alphaBeta true ⊥ ⊤ (shallowGapTree x y k)).time = 2` for every $k$: the leaf that
establishes $y$, and the leaf $x$ that refutes the second child. -/
theorem alphaBeta_shallowGapTree_time {x y : α} (hxy : x ≤ y) (hy : y < ⊤) (k : ℕ) :
    (alphaBeta true ⊥ ⊤ (shallowGapTree x y k)).time = 2 := by
  have hy' : y ≠ ⊤ := ne_of_lt hy
  simp [shallowGapTree, alphaBeta, alphaBetaList, hxy, hy']

/-- **Shallow search evaluates every leaf of the gap tree.** With $\bot < x \le y < \top$ in a
bounded linear order, `(alphaBetaShallow true ⊤ (shallowGapTree x y k)).time = k + 2`. The
hypothesis $\bot < x$ says the leaf at the bottom doesn't cut off against the trivial bound that's
all shallow search has left by then. -/
theorem alphaBetaShallow_shallowGapTree_time {x y : α} (hx : ⊥ < x) (hxy : x ≤ y) (hy : y < ⊤)
    (k : ℕ) : (alphaBetaShallow true ⊤ (shallowGapTree x y k)).time = k + 2 := by
  have hrep := alphaBetaShallowList_false_replicate_leaf (a := (⊥ : α)) (m := x) (y := y) hx hxy k
  have hy' : y ≠ ⊤ := ne_of_lt hy
  have hx' : x ≠ ⊥ := ne_of_gt hx
  simp [shallowGapTree, alphaBetaShallow, alphaBetaShallowList, hy', hx', hrep.2]
  omega

/-- **The gap tree is worth $y$.** With $x \le y < \top$ in a bounded linear order,
`minimax true (shallowGapTree x y k) = y`, so the two searches below are returning the same value
and differ only in work. -/
theorem minimax_shallowGapTree {x y : α} (hxy : x ≤ y) (hy : y < ⊤) (k : ℕ) :
    minimax true (shallowGapTree x y k) = y := by
  rw [← alphaBeta_bot_top true]
  have hy' : y ≠ ⊤ := ne_of_lt hy
  simp [shallowGapTree, alphaBeta, alphaBetaList, hxy, hy']

/-- **The gap between shallow and deep pruning is unbounded.** Let $\bot < x \le y < \top$ in a
bounded linear order. For every $k$ there's a game tree of minimax value $y$ on which shallow
pruning evaluates exactly $k$ more leaves than deep pruning, and deep pruning evaluates two leaves
however large $k$ is. This puts a number on the difference the chapter notes point to, for the
one-bound search defined here. -/
theorem shallowGapTree_gap {x y : α} (hx : ⊥ < x) (hxy : x ≤ y) (hy : y < ⊤) (k : ℕ) :
    ∃ t : GameTree α, minimax true t = y ∧ (alphaBeta true ⊥ ⊤ t).time = 2 ∧
      (alphaBetaShallow true ⊤ t).time - (alphaBeta true ⊥ ⊤ t).time = k :=
  ⟨shallowGapTree x y k, minimax_shallowGapTree hxy hy k, alphaBeta_shallowGapTree_time hxy hy k,
    by rw [alphaBetaShallow_shallowGapTree_time hx hxy hy k,
        alphaBeta_shallowGapTree_time hxy hy k]; omega⟩

/-! ## The worst case is the whole tree

Pruning isn't guaranteed by the algorithm alone. The family behind the two theorems below puts the
useful bound last at every node, and it does so with separated blocks rather than merely ordered
child values: the leaves below a node form an interval of integers, the children partition that
interval, a maximizer's blocks increase from the left and a minimizer's decrease. A bound that an
ancestor generated from an earlier sibling therefore lies outside the whole block now being
searched, so every node is searched with a window that strictly contains all of its leaves and no
cutoff can happen anywhere. Shallow search needs no separate argument, since its cost sits between
the deep cost and the leaf count. -/

section WorstCase

/-- An integer as an extended integer. -/
private def bint (n : ℤ) : EInt := (n : EInt)

@[simp] private theorem bint_le_bint {m n : ℤ} : bint m ≤ bint n ↔ m ≤ n := by simp [bint]

@[simp] private theorem bint_lt_bint {m n : ℤ} : bint m < bint n ↔ m < n := by simp [bint]

private theorem bot_lt_bint (n : ℤ) : (⊥ : EInt) < bint n := WithBot.bot_lt_coe _

private theorem bint_lt_top (n : ℤ) : bint n < (⊤ : EInt) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top n)

/-- Children whose starting points march along by a fixed step. Writing the list this way, rather
than as a map over a range, is what makes induction on the children follow the order in which the
search meets them. -/
private def offsetChildren (f : ℤ → GameTree EInt) (s : ℤ) : ℕ → ℤ → List (GameTree EInt)
  | 0, _ => []
  | k + 1, x => f x :: offsetChildren f s k (x + s)

private theorem offsetChildren_succ (f : ℤ → GameTree EInt) (s : ℤ) (k : ℕ) (x : ℤ) :
    offsetChildren f s (k + 1) x = f x :: offsetChildren f s k (x + s) := rfl

private theorem offsetChildren_length (f : ℤ → GameTree EInt) (s : ℤ) (k : ℕ) (x : ℤ) :
    (offsetChildren f s k x).length = k := by
  induction k generalizing x with
  | zero => simp [offsetChildren]
  | succ k ih => simp [offsetChildren, ih]

private theorem mem_offsetChildren {f : ℤ → GameTree EInt} {s : ℤ} {k : ℕ} {x : ℤ}
    {t : GameTree EInt} (h : t ∈ offsetChildren f s k x) : ∃ y, t = f y := by
  induction k generalizing x with
  | zero => simp [offsetChildren] at h
  | succ k ih =>
      simp only [offsetChildren, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, rfl⟩
      · exact ih h

/-- A uniform tree in which alpha-beta prunes nothing: the leaves below a node of depth `d`
starting at `x` are the integers from `x` to `x + b ^ d - 1`. -/
private def worstTree (b : ℕ) : Bool → ℕ → ℤ → GameTree EInt
  | _, 0, x => .leaf (bint x)
  | true, d + 1, x =>
      .node (offsetChildren (worstTree b false d) ((b ^ d : ℕ) : ℤ) b x)
  | false, d + 1, x =>
      .node (offsetChildren (worstTree b true d) (-((b ^ d : ℕ) : ℤ)) b
        (x + (((b - 1) * b ^ d : ℕ) : ℤ)))

private theorem worstTree_uniform (b : ℕ) (p : Bool) (d : ℕ) (x : ℤ) :
    Uniform b d (worstTree b p d x) := by
  induction d generalizing p x with
  | zero => cases p <;> exact .leaf _
  | succ d ih =>
      cases p <;> simp only [worstTree] <;>
        refine .node (offsetChildren_length _ _ _ _) fun t ht => ?_ <;>
        obtain ⟨y, rfl⟩ := mem_offsetChildren ht <;> exact ih _ _

/-- A maximizer's scan over increasing separated blocks visits every child in full, because the
bound each child establishes lies below the next block. -/
private theorem alphaBetaList_true_offsetChildren {f : ℤ → GameTree EInt} {W : ℤ} {C : ℕ}
    (hW : 0 < W)
    (h : ∀ z (a y : EInt), a < bint z → bint (z + W) ≤ y →
      (bint z ≤ (alphaBeta false a y (f z)).ret ∧
          (alphaBeta false a y (f z)).ret < bint (z + W)) ∧
        (alphaBeta false a y (f z)).time = C) (k : ℕ) :
    ∀ z (a y : EInt), a < bint z → bint (z + ((k + 1 : ℕ) : ℤ) * W) ≤ y →
      (bint z ≤ (alphaBetaList true a y (offsetChildren f W (k + 1) z)).ret ∧
          (alphaBetaList true a y (offsetChildren f W (k + 1) z)).ret <
            bint (z + ((k + 1 : ℕ) : ℤ) * W)) ∧
        (alphaBetaList true a y (offsetChildren f W (k + 1) z)).time = (k + 1) * C := by
  induction k with
  | zero =>
      intro z a y ha hy
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at hy ⊢
      have hfirst := h z a y ha hy
      have hmax : max a (alphaBeta false a y (f z)).ret = (alphaBeta false a y (f z)).ret :=
        max_eq_right (ha.le.trans hfirst.1.1)
      simp only [offsetChildren, alphaBetaList, TimeM.ret_bind, TimeM.time_bind, hmax]
      split_ifs <;> simp [hfirst.1.1, hfirst.1.2, hfirst.2]
  | succ k ih =>
      intro z a y ha hy
      have hkW : (0 : ℤ) ≤ (k : ℤ) * W :=
        mul_nonneg (by exact_mod_cast Nat.zero_le k) hW.le
      have hupper : bint (z + W) ≤ y := by
        apply le_trans _ hy
        simp only [bint_le_bint]
        push_cast
        linarith
      have hfirst := h z a y ha hupper
      have hmax : max a (alphaBeta false a y (f z)).ret = (alphaBeta false a y (f z)).ret :=
        max_eq_right (ha.le.trans hfirst.1.1)
      have he : z + W + ((k + 1 : ℕ) : ℤ) * W = z + ((k + 1 + 1 : ℕ) : ℤ) * W := by
        push_cast; ring
      have hrest := ih (z + W) (alphaBeta false a y (f z)).ret y hfirst.1.2 (he ▸ hy)
      have hstop : ¬ y ≤ (alphaBeta false a y (f z)).ret := by
        have := hfirst.1.2.trans_le hupper
        grind
      rw [offsetChildren_succ]
      simp only [alphaBetaList, TimeM.ret_bind, TimeM.time_bind, hmax, ite_eq_right hstop,
        hfirst.2, hrest.2]
      refine ⟨⟨?_, ?_⟩, by ring⟩
      · exact le_trans (by simp [hW.le]) hrest.1.1
      · rw [he] at hrest; exact hrest.1.2

/-- A minimizer's scan over decreasing separated blocks visits every child in full. -/
private theorem alphaBetaList_false_offsetChildren {f : ℤ → GameTree EInt} {W : ℤ} {C : ℕ}
    (hW : 0 < W)
    (h : ∀ z (a y : EInt), a < bint z → bint (z + W) ≤ y →
      (bint z ≤ (alphaBeta true a y (f z)).ret ∧
          (alphaBeta true a y (f z)).ret < bint (z + W)) ∧
        (alphaBeta true a y (f z)).time = C) (k : ℕ) :
    ∀ z (a y : EInt), a < bint z → bint (z + ((k + 1 : ℕ) : ℤ) * W) ≤ y →
      (bint z ≤
            (alphaBetaList false a y (offsetChildren f (-W) (k + 1) (z + (k : ℤ) * W))).ret ∧
          (alphaBetaList false a y (offsetChildren f (-W) (k + 1) (z + (k : ℤ) * W))).ret <
            bint (z + ((k + 1 : ℕ) : ℤ) * W)) ∧
        (alphaBetaList false a y (offsetChildren f (-W) (k + 1) (z + (k : ℤ) * W))).time =
          (k + 1) * C := by
  induction k with
  | zero =>
      intro z a y ha hy
      simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
        add_zero] at hy ⊢
      have hfirst := h z a y ha hy
      have hmin : min y (alphaBeta true a y (f z)).ret = (alphaBeta true a y (f z)).ret :=
        min_eq_right (hfirst.1.2.le.trans hy)
      simp only [offsetChildren, alphaBetaList, TimeM.ret_bind, TimeM.time_bind, hmin]
      split_ifs <;> simp [hfirst.1.1, hfirst.1.2, hfirst.2]
  | succ k ih =>
      intro z a y ha hy
      have hkW : (0 : ℤ) ≤ (k : ℤ) * W :=
        mul_nonneg (by exact_mod_cast Nat.zero_le k) hW.le
      have hbase : a < bint (z + ((k + 1 : ℕ) : ℤ) * W) := by
        apply lt_of_lt_of_le ha
        simp only [bint_le_bint]
        push_cast
        linarith
      have he1 : z + ((k + 1 : ℕ) : ℤ) * W + W = z + ((k + 1 + 1 : ℕ) : ℤ) * W := by
        push_cast; ring
      have hfirst := h (z + ((k + 1 : ℕ) : ℤ) * W) a y hbase (he1 ▸ hy)
      have hmin : min y (alphaBeta true a y (f (z + ((k + 1 : ℕ) : ℤ) * W))).ret =
          (alphaBeta true a y (f (z + ((k + 1 : ℕ) : ℤ) * W))).ret :=
        min_eq_right (hfirst.1.2.le.trans (he1 ▸ hy))
      have hrest := ih z a (alphaBeta true a y (f (z + ((k + 1 : ℕ) : ℤ) * W))).ret ha hfirst.1.1
      have hstop : ¬ (alphaBeta true a y (f (z + ((k + 1 : ℕ) : ℤ) * W))).ret ≤ a := by
        have := hbase.trans_le hfirst.1.1
        grind
      have hstart : z + ((k + 1 : ℕ) : ℤ) * W + -W = z + (k : ℤ) * W := by
        push_cast; ring
      rw [offsetChildren_succ, hstart]
      simp only [alphaBetaList, TimeM.ret_bind, TimeM.time_bind, hmin,
        ite_eq_right hstop, hfirst.2, hrest.2]
      refine ⟨⟨hrest.1.1, ?_⟩, by ring⟩
      refine hrest.1.2.trans_le ?_
      simp only [bint_le_bint]
      push_cast
      linarith

/-- Deep search of a worst-ordered tree with a window containing its interval returns a value in
that interval after evaluating every leaf. Both players go together, since each child belongs to
the opponent. -/
private theorem worstTree_spec (k d : ℕ) :
    ∀ x (a y : EInt), a < bint x →
      bint (x + (((k + 1) ^ d : ℕ) : ℤ)) ≤ y →
      ((bint x ≤ (alphaBeta true a y (worstTree (k + 1) true d x)).ret ∧
            (alphaBeta true a y (worstTree (k + 1) true d x)).ret <
              bint (x + (((k + 1) ^ d : ℕ) : ℤ))) ∧
          (alphaBeta true a y (worstTree (k + 1) true d x)).time = (k + 1) ^ d) ∧
        ((bint x ≤ (alphaBeta false a y (worstTree (k + 1) false d x)).ret ∧
            (alphaBeta false a y (worstTree (k + 1) false d x)).ret <
              bint (x + (((k + 1) ^ d : ℕ) : ℤ))) ∧
          (alphaBeta false a y (worstTree (k + 1) false d x)).time = (k + 1) ^ d) := by
  induction d with
  | zero =>
      intro x a y ha hy
      simp only [pow_zero, Nat.cast_one] at hy ⊢
      constructor <;> simp [worstTree, alphaBeta]
  | succ d ih =>
      intro x a y ha hy
      have hW : (0 : ℤ) < (((k + 1) ^ d : ℕ) : ℤ) := by
        exact_mod_cast pow_pos (Nat.succ_pos k) d
      have he : x + ((k + 1 : ℕ) : ℤ) * (((k + 1) ^ d : ℕ) : ℤ) =
          x + (((k + 1) ^ (d + 1) : ℕ) : ℤ) := by
        rw [pow_succ]
        push_cast
        ring
      constructor
      · have hlist := alphaBetaList_true_offsetChildren hW
          (f := worstTree (k + 1) false d) (C := (k + 1) ^ d)
          (fun z a y ha hy => (ih z a y ha hy).2) k x a y ha (he ▸ hy)
        simp only [worstTree, alphaBeta]
        rw [hlist.2]
        exact ⟨⟨hlist.1.1, he ▸ hlist.1.2⟩, by rw [pow_succ]; ring⟩
      · have hlist := alphaBetaList_false_offsetChildren hW
          (f := worstTree (k + 1) true d) (C := (k + 1) ^ d)
          (fun z a y ha hy => (ih z a y ha hy).1) k x a y ha (he ▸ hy)
        have hstart : x + (((k + 1 - 1) * (k + 1) ^ d : ℕ) : ℤ) =
            x + (k : ℤ) * (((k + 1) ^ d : ℕ) : ℤ) := by
          simp
        simp only [worstTree, alphaBeta, hstart]
        rw [hlist.2]
        exact ⟨⟨hlist.1.1, he ▸ hlist.1.2⟩, by rw [pow_succ]; ring⟩

omit [LinearOrder α] [BoundedOrder α] in
private theorem leavesList_eq_of_forall {c : ℕ} :
    ∀ {ts : List (GameTree α)}, (∀ t ∈ ts, leaves t = c) → leavesList ts = ts.length * c
  | [], _ => by simp [leavesList]
  | t :: ts, h => by
      simp only [leavesList, List.length_cons, h t List.mem_cons_self,
        leavesList_eq_of_forall (fun u hu => h u (List.mem_cons_of_mem t hu))]
      ring

omit [LinearOrder α] [BoundedOrder α] in
/-- **Leaves of a uniform tree.** A uniform tree of branching factor $k$ and depth $d$ has $k ^ d$
leaves, for values in any type at all. -/
theorem Uniform.leaves_eq {k d : ℕ} {t : GameTree α} (h : Uniform k d t) :
    leaves t = k ^ d := by
  induction h with
  | leaf x => rfl
  | node hlen hts ih =>
      simp only [leaves, leavesList_eq_of_forall ih, hlen, pow_succ]
      ring

/-- **The worst case for the maximizer is exact.** For every branching factor $k \ge 1$ and depth
$d$ there's a uniform tree over the extended integers, with minimax value strictly between $\bot$
and $\top$, on which deep fail-hard search, deep fail-soft search and shallow pruning all evaluate
every one of its $k ^ d$ leaves. The interior value matters: the tree isn't escaping work by
sitting at an end of the window, as the count in `alphaBeta_leafCount_perfect` also requires.
For interior-valued uniform trees, that count and the matching lower bound in
`CSLibExt.Algorithms.Lean.GameTree.KnuthMooreLowerBound` identify
$k ^ {\lceil d/2 \rceil} + k ^ {\lfloor d/2 \rfloor} - 1$ as the best leaf cost in their
respective models, while this tree attains the whole-tree upper bound $k ^ d$. The two ends aren't
stated over one common value type here, and nothing here claims that every count between them
occurs. -/
theorem exists_uniform_alphaBeta_true_time_eq_pow {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ t : GameTree EInt, Uniform k d t ∧ ⊥ < minimax true t ∧ minimax true t < ⊤ ∧
      (alphaBeta true ⊥ ⊤ t).time = k ^ d ∧ (alphaBetaSoft true ⊥ ⊤ t).time = k ^ d ∧
      (alphaBetaShallow true ⊤ t).time = k ^ d := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := (worstTree_spec k d 0 ⊥ ⊤ (bot_lt_bint 0) le_top).1
  have hval := alphaBeta_bot_top true (worstTree (k + 1) true d 0)
  have hbot : (⊥ : EInt) < ⊤ := (bot_lt_bint 0).trans (bint_lt_top 0)
  refine ⟨worstTree (k + 1) true d 0, worstTree_uniform _ _ _ _,
    (bot_lt_bint 0).trans_le (hval ▸ h.1.1), (hval ▸ h.1.2).trans (bint_lt_top _), h.2, ?_, ?_⟩
  · rw [alphaBetaSoft_time_eq_alphaBeta true _ hbot]; exact h.2
  · exact le_antisymm
      ((alphaBetaShallow_time_le true ⊤ _).trans_eq (worstTree_uniform _ _ _ _).leaves_eq)
      (h.2 ▸ alphaBeta_true_time_le_alphaBetaShallow _ hbot le_rfl)

/-- **The worst case for the minimizer is exact.** For every branching factor $k \ge 1$ and depth
$d$ there's a uniform tree over the extended integers, with minimax value strictly between $\bot$
and $\top$, on which deep fail-hard search, deep fail-soft search and shallow pruning for the
minimizer all evaluate every one of its $k ^ d$ leaves. -/
theorem exists_uniform_alphaBeta_false_time_eq_pow {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ t : GameTree EInt, Uniform k d t ∧ ⊥ < minimax false t ∧ minimax false t < ⊤ ∧
      (alphaBeta false ⊥ ⊤ t).time = k ^ d ∧ (alphaBetaSoft false ⊥ ⊤ t).time = k ^ d ∧
      (alphaBetaShallow false ⊥ t).time = k ^ d := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := (worstTree_spec k d 0 ⊥ ⊤ (bot_lt_bint 0) le_top).2
  have hval := alphaBeta_bot_top false (worstTree (k + 1) false d 0)
  have hbot : (⊥ : EInt) < ⊤ := (bot_lt_bint 0).trans (bint_lt_top 0)
  refine ⟨worstTree (k + 1) false d 0, worstTree_uniform _ _ _ _,
    (bot_lt_bint 0).trans_le (hval ▸ h.1.1), (hval ▸ h.1.2).trans (bint_lt_top _), h.2, ?_, ?_⟩
  · rw [alphaBetaSoft_time_eq_alphaBeta false _ hbot]; exact h.2
  · exact le_antisymm
      ((alphaBetaShallow_time_le false ⊥ _).trans_eq (worstTree_uniform _ _ _ _).leaves_eq)
      (h.2 ▸ alphaBeta_false_time_le_alphaBetaShallow _ hbot le_rfl)

end WorstCase

end Cslib.Algorithms.Lean.AlphaBeta
