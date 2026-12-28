/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Alpha_Beta_Pruning/Alpha_Beta_Linear.thy` (Archive of Formal Proofs, entry
`Alpha-Beta Pruning`, https://www.isa-afp.org/entries/Alpha_Beta_Pruning.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import Mathlib.Data.EReal.Operations

/-!
# Negamax evaluation and negated alpha-beta pruning

Negamax uses one maximizing function for both players. A child is searched in the negated
window, and its answer is negated on return, because a gain for the player who moves there is a
loss for the player at the parent. This file gives the negamax form of alpha-beta pruning whose
absence `CSLibExt.Algorithms.Lean.GameTree.KnuthMooreCritical` notes, together with its
correspondence with the two-player `alphaBeta` and `alphaBetaSoft`:

* `negamax`: negamax evaluation, with `minimax_true_eq_negamax` and `minimax_false_eq_negamax`
  for the two players.
* `alphaBetaNegamax` and `alphaBetaNegamaxSoft`: the fail-hard and fail-soft searches, each with
  the same `TimeM` cost of one unit per leaf evaluated as the two-player searches.
* `alphaBeta_true_eq_alphaBetaNegamax`, `alphaBeta_false_eq_alphaBetaNegamax` and the fail-soft
  pair: the two-player search *is* the negated search on a tree whose leaves carry alternating
  signs. The minimizer's equations negate the window and negate the answer back.

The correspondence is an equality of `TimeM` computations rather than of returned values, and it
holds for every window, crossed and single-point windows included. Correctness and cost therefore
transfer from the two-player results instead of repeating their inductions: Fishburn's relation
for both negated searches, exactness of the fail-soft search for a value in the closed window,
the fail-hard result bounding the fail-soft one, equal leaf counts for the two, and the effect of
narrowing the window.

## The value type

The searches need less than a numeric type. `DeMorganOrder` asks only that negation undo itself
and turn `min` into `max`, the two properties (27.8) of the source, and the extended reals form
the instance in this file. The name was coined for that development, as its chapter notes say,
and the class isn't the general De Morgan algebra of a distributive lattice with an involution;
reusable lattice theory of that kind would belong in `MathlibExt`, by the library roles. What
lives here is a `Prop`-valued bundle of the two assumptions game values need, so it carries no
data, creates no instance diamond over `Neg`, and belongs with the search that uses it. It should
move only when a second consumer wants the same bundle for its own sake.

Two choices keep the assumptions weak. `DeMorganOrder` doesn't bundle `BoundedOrder`, although
the source does, so the fail-hard search and its correspondence hold over any linear order; bounds
enter only where an empty node or an accumulator needs one. The definitions don't need the class
at all, since writing the recursion takes just `Neg`. Note that `Fin n` is not an instance: its
negation is modular, so it doesn't reverse the order.

The rightward, clamped, delayed-test and distributive-lattice negated searches of the Archive
entry aren't here.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.3)][nipkow2025functional]
* [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
  `Alpha_Beta_Linear.thy`)][nipkow2024alphabeta]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

variable {α : Type u}

/-! ## De Morgan orders -/

/-- **De Morgan order.** A linear order with a negation is a De Morgan order when negation undoes
itself, $-{-x} = x$, and turns the smaller of two values into the larger of their negations,
$-\min(x, y) = \max(-x, -y)$. The source assumes a bounded linear order throughout. This class
keeps only the two properties in (27.8): the order need not be bounded here, and no arithmetic is
asked for.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3, (27.8))][nipkow2025functional]. -/
class DeMorganOrder (α : Type u) [LinearOrder α] [Neg α] : Prop where
  /-- Negation undoes itself. -/
  neg_neg (x : α) : - -x = x
  /-- Negation turns `min` into `max`. -/
  neg_min (x y : α) : -(min x y) = max (-x) (-y)

namespace DeMorganOrder

variable [LinearOrder α] [Neg α] [DeMorganOrder α]

/-- **Negation reverses the order.** In a De Morgan order, $x \le y$ gives $-y \le -x$. -/
theorem neg_le_of_le {x y : α} (h : x ≤ y) : -y ≤ -x := by
  have h' : -(min x y) = -x := by rw [min_eq_left h]
  rw [DeMorganOrder.neg_min] at h'
  exact h' ▸ le_max_right _ _

/-- **Negation reverses weak comparisons.** In a De Morgan order, $-x \le -y$ exactly when
$y \le x$. -/
theorem neg_le_neg_iff {x y : α} : -x ≤ -y ↔ y ≤ x := by
  constructor <;> intro h
  · have := neg_le_of_le h
    rwa [DeMorganOrder.neg_neg, DeMorganOrder.neg_neg] at this
  · exact neg_le_of_le h

/-- **Negation reverses strict comparisons.** In a De Morgan order, $-x < -y$ exactly when
$y < x$, so negating a window doesn't change whether it's empty. -/
theorem neg_lt_neg_iff {x y : α} : -x < -y ↔ y < x := by
  simp only [lt_iff_le_and_ne, neg_le_neg_iff]
  constructor <;> rintro ⟨h, hne⟩ <;> refine ⟨h, fun he => hne ?_⟩
  · rw [he]
  · have := congrArg Neg.neg he
    simp only [DeMorganOrder.neg_neg] at this
    exact this.symm

/-- **Negation turns `max` into `min`.** In a De Morgan order,
$-\max(x, y) = \min(-x, -y)$, the dual of the defining property. -/
theorem neg_max (x y : α) : -(max x y) = min (-x) (-y) := by
  have h := DeMorganOrder.neg_min (-x) (-y)
  simp only [DeMorganOrder.neg_neg] at h
  rw [← h, DeMorganOrder.neg_neg]

variable [BoundedOrder α]

/-- **Negation sends the bottom to the top.** In a bounded De Morgan order, $-\bot = \top$, which
is why one accumulator starting value serves both players. -/
theorem neg_bot : (-(⊥ : α)) = ⊤ := by
  apply le_antisymm le_top
  have h := neg_le_of_le (bot_le (a := (-(⊤ : α))))
  rwa [DeMorganOrder.neg_neg] at h

/-- **Negation sends the top to the bottom.** In a bounded De Morgan order, $-\top = \bot$. -/
theorem neg_top : (-(⊤ : α)) = ⊥ := by
  have h := congrArg Neg.neg (neg_bot (α := α))
  simp only [DeMorganOrder.neg_neg] at h
  exact h.symm

end DeMorganOrder

/-- The extended reals are a De Morgan order, the numeric value type the source has in mind:
negation exchanges $-\infty$ and $+\infty$ and reverses the order on the finite values.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, the `ereal` instance of
`de_morgan_order`)][nipkow2024alphabeta]. -/
instance instDeMorganOrderEReal : DeMorganOrder EReal where
  neg_neg x := neg_neg x
  neg_min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (EReal.neg_le_neg_iff.mpr h)]
    · rw [min_eq_right h, max_eq_right (EReal.neg_le_neg_iff.mpr h)]

/-! ## Signing a tree

Leaves of an ordinary game tree say what a position is worth to one fixed player. Negamax wants
each leaf read from the side of the player who would move there, and `negateTree` supplies that
signing. The flag says whether the root already belongs to the opponent, so it flips at every
level and leaves at different depths are signed by their own depth. -/

section SignedTree

variable [Neg α]

mutual
/-- **Tree with alternating leaf signs.** Given a flag $f$ and a game tree whose values can be
negated, `negateTree f t` keeps the shape of $t$ and negates exactly the leaves at the levels
where the player to move isn't the one the original values favor: a leaf is negated when $f$ is
`true`, and the children of an inner node are signed with the flag flipped.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.1, `negate`)][nipkow2025functional]. -/
def negateTree : Bool → GameTree α → GameTree α
  | f, .leaf x => .leaf (if f then -x else x)
  | f, .node ts => .node (negateTreeList (!f) ts)

/-- **A list of trees with alternating leaf signs.** `negateTreeList f ts` signs every tree in
$ts$ with the same flag $f$, which is what the children of one node want, since the same player
moves at all of them. -/
def negateTreeList : Bool → List (GameTree α) → List (GameTree α)
  | _, [] => []
  | f, t :: ts => negateTree f t :: negateTreeList f ts
end

mutual
/-- **Signing a tree twice gives it back.** In a De Morgan order, `negateTree f (negateTree f t)`
is $t$ again, for either flag. The correspondence below can therefore be read in both directions.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`negate_negate`)][nipkow2024alphabeta]. -/
theorem negateTree_negateTree [LinearOrder α] [DeMorganOrder α] :
    ∀ (f : Bool) (t : GameTree α), negateTree f (negateTree f t) = t
  | f, .leaf x => by cases f <;> simp [negateTree, DeMorganOrder.neg_neg]
  | f, .node ts => by
      simp only [negateTree]
      rw [negateTreeList_negateTreeList (!f) ts]

/-- **Signing a list of trees twice gives it back.** In a De Morgan order,
`negateTreeList f (negateTreeList f ts)` is $ts$, for either flag. -/
theorem negateTreeList_negateTreeList [LinearOrder α] [DeMorganOrder α] :
    ∀ (f : Bool) (ts : List (GameTree α)), negateTreeList f (negateTreeList f ts) = ts
  | _, [] => rfl
  | f, t :: ts => by
      simp only [negateTreeList, negateTree_negateTree f t,
        negateTreeList_negateTreeList f ts]
end

mutual
/-- **Signing a tree doesn't change its leaves' number.** For either flag,
`leaves (negateTree f t) = leaves t`, since only leaf values change. Cost bounds for the negated
searches go through this. -/
theorem leaves_negateTree : ∀ (f : Bool) (t : GameTree α), leaves (negateTree f t) = leaves t
  | f, .leaf x => by cases f <;> simp [negateTree, leaves]
  | f, .node ts => by
      simp only [negateTree, leaves]
      exact leavesList_negateTreeList (!f) ts

/-- **Signing a list of trees doesn't change the leaf count.** For either flag,
`leavesList (negateTreeList f ts) = leavesList ts`. -/
theorem leavesList_negateTreeList :
    ∀ (f : Bool) (ts : List (GameTree α)), leavesList (negateTreeList f ts) = leavesList ts
  | _, [] => rfl
  | f, t :: ts => by
      simp only [negateTreeList, leavesList, leaves_negateTree f t,
        leavesList_negateTreeList f ts]
end

end SignedTree

/-! ## Negamax evaluation -/

section Evaluation

variable [LinearOrder α] [Neg α] [BoundedOrder α]

mutual
/-- **Negamax value.** Let values lie in a bounded linear order with a negation. The negamax value
of a leaf is the value it carries, and the negamax value of an inner node is the best, over its
children, of the negated negamax values of those children. A node without moves is worth $\bot$,
the maximizer's convention, because there's only one player in the recursion.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.1, `negmax`)][nipkow2025functional]. -/
def negamax : GameTree α → α
  | .leaf x => x
  | .node ts => negamaxList ts

/-- **Negamax value of a list of positions.** Over a bounded linear order with a negation, the
value of a list of game trees is the maximum of the negated negamax values of its members, or
$\bot$ if the list is empty. -/
def negamaxList : List (GameTree α) → α
  | [] => ⊥
  | t :: ts => max (-negamax t) (negamaxList ts)
end

mutual
/-- **Negamax computes the maximizer's minimax value ((27.9)).** In a bounded De Morgan order,
`minimax true t = negamax (negateTree false t)`: once the leaves carry alternating signs for a
maximizer to move first, one maximizing recursion does the work of both players.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.1, (27.9))][nipkow2025functional]. -/
theorem minimax_true_eq_negamax [DeMorganOrder α] :
    ∀ t : GameTree α, minimax true t = negamax (negateTree false t)
  | .leaf x => by simp [minimax, negamax, negateTree]
  | .node ts => by
      simp only [minimax, negamax, negateTree, Bool.not_false]
      exact minimaxList_true_eq_negamaxList ts

/-- **Negamax computes the minimizer's minimax value ((27.10)).** In a bounded De Morgan order,
`minimax false t = -negamax (negateTree true t)`. The extra negation is the change of viewpoint
back to the player the original leaves favor.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.1, (27.10))][nipkow2025functional]. -/
theorem minimax_false_eq_negamax [DeMorganOrder α] :
    ∀ t : GameTree α, minimax false t = -negamax (negateTree true t)
  | .leaf x => by simp [minimax, negamax, negateTree, DeMorganOrder.neg_neg]
  | .node ts => by
      simp only [minimax, negamax, negateTree, Bool.not_true]
      exact minimaxList_false_eq_negamaxList ts

/-- **The maximizer's list value by negamax.** In a bounded De Morgan order,
`minimaxList true ts = negamaxList (negateTreeList true ts)`, since the minimizer moves at every
child. -/
theorem minimaxList_true_eq_negamaxList [DeMorganOrder α] :
    ∀ ts : List (GameTree α), minimaxList true ts = negamaxList (negateTreeList true ts)
  | [] => rfl
  | t :: ts => by
      simp only [minimaxList, negamaxList, negateTreeList, minimax_false_eq_negamax t,
        minimaxList_true_eq_negamaxList ts]

/-- **The minimizer's list value by negamax.** In a bounded De Morgan order,
`minimaxList false ts = -negamaxList (negateTreeList false ts)`. The empty list is where
$-\bot = \top$ does its work. -/
theorem minimaxList_false_eq_negamaxList [DeMorganOrder α] :
    ∀ ts : List (GameTree α), minimaxList false ts = -negamaxList (negateTreeList false ts)
  | [] => by simp [minimaxList, negamaxList, negateTreeList, DeMorganOrder.neg_bot]
  | t :: ts => by
      simp only [minimaxList, negamaxList, negateTreeList, minimax_true_eq_negamax t,
        minimaxList_false_eq_negamaxList ts, DeMorganOrder.neg_max, DeMorganOrder.neg_neg]
end

/-- **The negamax value as a minimax value.** In a bounded De Morgan order,
`negamax t = minimax true (negateTree false t)`, which is (27.9) read from the other side and the
form correctness of the negated searches transfers through.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`negmax_maxmin`)][nipkow2024alphabeta]. -/
theorem negamax_eq_minimax_true [DeMorganOrder α] (t : GameTree α) :
    negamax t = minimax true (negateTree false t) := by
  rw [minimax_true_eq_negamax, negateTree_negateTree]

/-- **The negamax list value as a minimax list value.** In a bounded De Morgan order,
`negamaxList ts = minimaxList true (negateTreeList true ts)`. -/
theorem negamaxList_eq_minimaxList_true [DeMorganOrder α] (ts : List (GameTree α)) :
    negamaxList ts = minimaxList true (negateTreeList true ts) := by
  rw [minimaxList_true_eq_negamaxList, negateTreeList_negateTreeList]

end Evaluation

/-! ## The negated searches

Both searches keep the scan of their two-player counterpart and drop the player flag. Where
`alphaBetaList true` hands a child the current window, `alphaBetaNegamaxList` hands it the
negated window and negates what comes back; the cutoff test doesn't change. -/

section Searches

variable [LinearOrder α] [Neg α]

mutual
/-- **Fail-hard alpha-beta pruning by negation.** For values $a$ and $b$ in a linear order with a
negation, the negated fail-hard search with window $[a, b]$ returns the value of a leaf at a cost
of one unit, and on an inner node runs the negated scan of its children. There's no player
argument, since negation flips the player at every level.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.2, `ab_negmax`)][nipkow2025functional]. -/
def alphaBetaNegamax : α → α → GameTree α → TimeM ℕ α
  | _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | a, b, .node ts => alphaBetaNegamaxList a b ts

/-- **Fail-hard negated scan of the children.** Given a window $[a, b]$ in a linear order with a
negation and a list of game trees, the scan searches each child with the negated window
$[-b, -a]$, negates the answer, and raises $a$ to the larger of $a$ and that value. It stops as
soon as $b$ is at most the new $a$, returning it, and otherwise returns the final $a$, which is
$a$ itself for an empty list. The cost is the total cost of the children evaluated.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.2, `ab_negmaxs`)][nipkow2025functional]. -/
def alphaBetaNegamaxList : α → α → List (GameTree α) → TimeM ℕ α
  | a, _, [] => pure a
  | a, b, t :: ts => do
      let v ← alphaBetaNegamax (-b) (-a) t
      let a' := max a (-v)
      if b ≤ a' then pure a' else alphaBetaNegamaxList a' b ts
end

/-- **Lower bound for the fail-hard negated scan.** For all $a$ and $b$ in a linear order with a
negation and every list of game trees, the negated scan returns at least $a$, with no assumption
on the window or on negation.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.2)][nipkow2025functional]. -/
theorem le_alphaBetaNegamaxList (a b : α) :
    ∀ ts : List (GameTree α), a ≤ (alphaBetaNegamaxList a b ts).ret
  | [] => le_refl a
  | t :: ts => by
      simp only [alphaBetaNegamaxList, TimeM.ret_bind]
      split_ifs
      · exact le_max_left _ _
      · exact (le_max_left a _).trans (le_alphaBetaNegamaxList _ b ts)

mutual
/-- **Fail-hard negated search evaluates at most as many leaves as the tree has.** For all $a$ and
$b$ in a linear order with a negation and every game tree $t$,
`(alphaBetaNegamax a b t).time ≤ leaves t`, crossed windows included. Derived here, since the
source has no cost monad, and proved directly rather than through the correspondence so that it
asks nothing of negation. -/
theorem alphaBetaNegamax_time_le : ∀ (a b : α) (t : GameTree α),
    (alphaBetaNegamax a b t).time ≤ leaves t
  | _, _, .leaf x => by simp [alphaBetaNegamax, leaves]
  | a, b, .node ts => by
      simp only [alphaBetaNegamax, leaves]
      exact alphaBetaNegamaxList_time_le a b ts

/-- **Cost of the fail-hard negated scan.** For all $a$ and $b$ in a linear order with a negation
and every list $ts$ of game trees, the negated scan evaluates at most as many leaves as the trees
in $ts$ have in total. Derived here. -/
theorem alphaBetaNegamaxList_time_le : ∀ (a b : α) (ts : List (GameTree α)),
    (alphaBetaNegamaxList a b ts).time ≤ leavesList ts
  | _, _, [] => by simp [alphaBetaNegamaxList, leavesList]
  | a, b, t :: ts => by
      have h1 := alphaBetaNegamax_time_le (-b) (-a) t
      have h2 := alphaBetaNegamaxList_time_le
        (max a (-(alphaBetaNegamax (-b) (-a) t).ret)) b ts
      simp only [alphaBetaNegamaxList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
end

variable [BoundedOrder α]

mutual
/-- **Fail-soft alpha-beta pruning by negation.** Over a bounded linear order with a negation, the
negated fail-soft search with window $[a, b]$ returns the value of a leaf at a cost of one unit,
and on an inner node runs the fail-soft negated scan of its children with the accumulator starting
at $\bot$. One starting value serves both players, because $-\bot = \top$ in a De Morgan order.
The chapter doesn't cover this variant; it's the Archive entry's extension.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_negmax'`)][nipkow2024alphabeta]. -/
def alphaBetaNegamaxSoft : α → α → GameTree α → TimeM ℕ α
  | _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | a, b, .node ts => alphaBetaNegamaxSoftList a b ⊥ ts

/-- **Fail-soft negated scan of the children.** Given a window $[a, b]$, an accumulator $m$
holding the best value seen so far, and a list of game trees over a bounded linear order with a
negation, the scan searches each child with the window $[-b, -\max(m, a)]$, negates the answer,
and raises $m$ to include it. It stops as soon as $b \le m$ and returns the accumulator itself
either way, $m$ for an empty list, rather than an end of the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_negmaxs'`)][nipkow2024alphabeta]. -/
def alphaBetaNegamaxSoftList : α → α → α → List (GameTree α) → TimeM ℕ α
  | _, _, m, [] => pure m
  | a, b, m, t :: ts => do
      let v ← alphaBetaNegamaxSoft (-b) (-(max m a)) t
      let m' := max m (-v)
      if b ≤ m' then pure m' else alphaBetaNegamaxSoftList a b m' ts
end

/-- **The fail-soft negated scan never goes below its accumulator.** For all $a$, $b$ and $m$ in a
bounded linear order with a negation and every list of game trees, the scan returns at least $m$,
with no assumption on the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_negmaxs'_ge_a`)][nipkow2024alphabeta]. -/
theorem le_alphaBetaNegamaxSoftList (a b m : α) :
    ∀ ts : List (GameTree α), m ≤ (alphaBetaNegamaxSoftList a b m ts).ret
  | [] => le_refl m
  | t :: ts => by
      simp only [alphaBetaNegamaxSoftList, TimeM.ret_bind]
      split_ifs
      · exact le_max_left _ _
      · exact (le_max_left m _).trans (le_alphaBetaNegamaxSoftList a b _ ts)

mutual
/-- **Fail-soft negated search evaluates at most as many leaves as the tree has.** For all $a$ and
$b$ in a bounded linear order with a negation and every game tree $t$,
`(alphaBetaNegamaxSoft a b t).time ≤ leaves t`. Derived here, and proved directly for the same
reason as the fail-hard bound. -/
theorem alphaBetaNegamaxSoft_time_le : ∀ (a b : α) (t : GameTree α),
    (alphaBetaNegamaxSoft a b t).time ≤ leaves t
  | _, _, .leaf x => by simp [alphaBetaNegamaxSoft, leaves]
  | a, b, .node ts => by
      simp only [alphaBetaNegamaxSoft, leaves]
      exact alphaBetaNegamaxSoftList_time_le a b ⊥ ts

/-- **Cost of the fail-soft negated scan.** For all $a$, $b$ and $m$ in a bounded linear order with
a negation and every list $ts$, the negated fail-soft scan evaluates at most as many leaves as the
trees in $ts$ have in total. Derived here. -/
theorem alphaBetaNegamaxSoftList_time_le : ∀ (a b m : α) (ts : List (GameTree α)),
    (alphaBetaNegamaxSoftList a b m ts).time ≤ leavesList ts
  | _, _, _, [] => by simp [alphaBetaNegamaxSoftList, leavesList]
  | a, b, m, t :: ts => by
      have h1 := alphaBetaNegamaxSoft_time_le (-b) (-(max m a)) t
      have h2 := alphaBetaNegamaxSoftList_time_le a b
        (max m (-(alphaBetaNegamaxSoft (-b) (-(max m a)) t).ret)) ts
      simp only [alphaBetaNegamaxSoftList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
end

end Searches

/-! ## Correspondence with the two-player searches

Exercise 27.7 asks for the fail-hard equation and mentions three more that come with it. All four
are here, and so are the fail-soft four, derived here in this form. Stating them
as equalities of `TimeM` computations is the point: a value equation alone would leave the leaf
counts below needing their own inductions. A `TimeM` equality still says nothing about which
positions a search examines, since an empty inner node costs nothing. -/

section Correspondence

variable [LinearOrder α] [Neg α]

omit [LinearOrder α] in
/-- Negating a `TimeM` result before binding is negating the value the continuation sees. -/
private theorem neg_map_bind (m : TimeM ℕ α) (k : α → TimeM ℕ α) :
    ((Neg.neg <$> m) >>= k) = (m >>= fun v => k (-v)) := rfl

omit [LinearOrder α] in
/-- Negating a `TimeM` bind is negating inside the continuation. -/
private theorem neg_map_bind' (m : TimeM ℕ α) (k : α → TimeM ℕ α) :
    (Neg.neg <$> (m >>= k)) = (m >>= fun v => Neg.neg <$> k v) := rfl

mutual
/-- **The maximizer's fail-hard search is the negated search (Exercise 27.7).** In a De Morgan
order, for every window $[a, b]$ and game tree $t$,
`alphaBeta true a b t = alphaBetaNegamax a b (negateTree false t)` as `TimeM` computations, so
the two return the same value after evaluating the same number of leaves. No assumption on the
window is needed, and no claim about which positions either search examines is made.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.3, Exercise 27.7)][nipkow2025functional]. -/
theorem alphaBeta_true_eq_alphaBetaNegamax [DeMorganOrder α] :
    ∀ (a b : α) (t : GameTree α),
      alphaBeta true a b t = alphaBetaNegamax a b (negateTree false t)
  | a, b, .leaf x => by simp [alphaBeta, alphaBetaNegamax, negateTree]
  | a, b, .node ts => by
      simp only [alphaBeta, alphaBetaNegamax, negateTree, Bool.not_false]
      exact alphaBetaList_true_eq_alphaBetaNegamaxList a b ts

/-- **The minimizer's fail-hard search is the negated search.** In a De Morgan order, for every
window $[a, b]$ and game tree $t$, `alphaBeta false a b t` is the negated search of
`negateTree true t` with the window $[-b, -a]$, with its answer negated back.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `ab_max_negmax`, minimizing
tree part)][nipkow2024alphabeta]. -/
theorem alphaBeta_false_eq_alphaBetaNegamax [DeMorganOrder α] :
    ∀ (a b : α) (t : GameTree α),
      alphaBeta false a b t = Neg.neg <$> alphaBetaNegamax (-b) (-a) (negateTree true t)
  | a, b, .leaf x => by simp [alphaBeta, alphaBetaNegamax, negateTree, DeMorganOrder.neg_neg]
  | a, b, .node ts => by
      simp only [alphaBeta, alphaBetaNegamax, negateTree, Bool.not_true]
      exact alphaBetaList_false_eq_alphaBetaNegamaxList a b ts

/-- **The maximizer's fail-hard scan is the negated scan.** In a De Morgan order, for every window
$[a, b]$ and list $ts$ of game trees,
`alphaBetaList true a b ts = alphaBetaNegamaxList a b (negateTreeList true ts)`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `ab_max_negmax`, maximizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaList_true_eq_alphaBetaNegamaxList [DeMorganOrder α] :
    ∀ (a b : α) (ts : List (GameTree α)),
      alphaBetaList true a b ts = alphaBetaNegamaxList a b (negateTreeList true ts)
  | a, b, [] => by simp [alphaBetaList, alphaBetaNegamaxList, negateTreeList]
  | a, b, t :: ts => by
      simp only [alphaBetaList, alphaBetaNegamaxList, negateTreeList]
      rw [alphaBeta_false_eq_alphaBetaNegamax a b t, neg_map_bind]
      congr 1
      funext v
      by_cases hc : b ≤ max a (-v)
      · simp [hc]
      · simp [hc, alphaBetaList_true_eq_alphaBetaNegamaxList (max a (-v)) b ts]

/-- **The minimizer's fail-hard scan is the negated scan.** In a De Morgan order, for every window
$[a, b]$ and list $ts$, `alphaBetaList false a b ts` is the negated scan of
`negateTreeList false ts` with the window $[-b, -a]$, with its answer negated back. The empty
list needs only $-{-b} = b$, which is why this half doesn't ask for bounds either.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `ab_max_negmax`, minimizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaList_false_eq_alphaBetaNegamaxList [DeMorganOrder α] :
    ∀ (a b : α) (ts : List (GameTree α)),
      alphaBetaList false a b ts =
        Neg.neg <$> alphaBetaNegamaxList (-b) (-a) (negateTreeList false ts)
  | a, b, [] => by
      simp [alphaBetaList, alphaBetaNegamaxList, negateTreeList, DeMorganOrder.neg_neg]
  | a, b, t :: ts => by
      simp only [alphaBetaList, alphaBetaNegamaxList, negateTreeList, DeMorganOrder.neg_neg]
      rw [alphaBeta_true_eq_alphaBetaNegamax a b t, neg_map_bind']
      congr 1
      funext v
      have hcond : (-a ≤ max (-b) (-v)) ↔ min b v ≤ a := by
        rw [← DeMorganOrder.neg_min]
        exact DeMorganOrder.neg_le_neg_iff
      by_cases hc : min b v ≤ a
      · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        simp [DeMorganOrder.neg_max, DeMorganOrder.neg_neg]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h)),
          alphaBetaList_false_eq_alphaBetaNegamaxList a (min b v) ts, DeMorganOrder.neg_min]
end

variable [BoundedOrder α]

mutual
/-- **The maximizer's fail-soft search is the negated fail-soft search.** In a bounded De Morgan
order, for every window $[a, b]$ and game tree $t$,
`alphaBetaSoft true a b t = alphaBetaNegamaxSoft a b (negateTree false t)` as `TimeM`
computations. Derived here in this `TimeM` form. -/
theorem alphaBetaSoft_true_eq_alphaBetaNegamaxSoft [DeMorganOrder α] :
    ∀ (a b : α) (t : GameTree α),
      alphaBetaSoft true a b t = alphaBetaNegamaxSoft a b (negateTree false t)
  | a, b, .leaf x => by simp [alphaBetaSoft, alphaBetaNegamaxSoft, negateTree]
  | a, b, .node ts => by
      simp only [alphaBetaSoft, alphaBetaNegamaxSoft, negateTree, Bool.not_false]
      exact alphaBetaSoftList_true_eq_alphaBetaNegamaxSoftList a b ⊥ ts

/-- **The minimizer's fail-soft search is the negated fail-soft search.** In a bounded De Morgan
order, for every window $[a, b]$ and game tree $t$, `alphaBetaSoft false a b t` is the negated
fail-soft search of `negateTree true t` with the window $[-b, -a]$, with its answer negated back.
The minimizer's accumulator starts at $\top$ and the negated one at $\bot$, and $-\top = \bot$ is
what reconciles them. Derived here. -/
theorem alphaBetaSoft_false_eq_alphaBetaNegamaxSoft [DeMorganOrder α] :
    ∀ (a b : α) (t : GameTree α),
      alphaBetaSoft false a b t =
        Neg.neg <$> alphaBetaNegamaxSoft (-b) (-a) (negateTree true t)
  | a, b, .leaf x => by
      simp [alphaBetaSoft, alphaBetaNegamaxSoft, negateTree, DeMorganOrder.neg_neg]
  | a, b, .node ts => by
      simp only [alphaBetaSoft, alphaBetaNegamaxSoft, negateTree, Bool.not_true]
      have h := alphaBetaSoftList_false_eq_alphaBetaNegamaxSoftList a b (⊤ : α) ts
      rwa [DeMorganOrder.neg_top] at h

/-- **The maximizer's fail-soft scan is the negated fail-soft scan.** In a bounded De Morgan order,
for every window $[a, b]$, accumulator $m$ and list $ts$, the maximizer's fail-soft scan of $ts$
is the negated scan of `negateTreeList true ts` with the same window and accumulator. Derived
here. -/
theorem alphaBetaSoftList_true_eq_alphaBetaNegamaxSoftList [DeMorganOrder α] :
    ∀ (a b m : α) (ts : List (GameTree α)),
      alphaBetaSoftList true a b m ts =
        alphaBetaNegamaxSoftList a b m (negateTreeList true ts)
  | a, b, m, [] => by simp [alphaBetaSoftList, alphaBetaNegamaxSoftList, negateTreeList]
  | a, b, m, t :: ts => by
      simp only [alphaBetaSoftList, alphaBetaNegamaxSoftList, negateTreeList]
      rw [alphaBetaSoft_false_eq_alphaBetaNegamaxSoft (max m a) b t, neg_map_bind]
      congr 1
      funext v
      by_cases hc : b ≤ max m (-v)
      · simp [hc]
      · simp [hc,
          alphaBetaSoftList_true_eq_alphaBetaNegamaxSoftList a b (max m (-v)) ts]

/-- **The minimizer's fail-soft scan is the negated fail-soft scan.** In a bounded De Morgan order,
for every window $[a, b]$, accumulator $m$ and list $ts$, the minimizer's fail-soft scan of $ts$
is the negated scan of `negateTreeList false ts` with window $[-b, -a]$ and accumulator $-m$, with
its answer negated back. Derived here. -/
theorem alphaBetaSoftList_false_eq_alphaBetaNegamaxSoftList [DeMorganOrder α] :
    ∀ (a b m : α) (ts : List (GameTree α)),
      alphaBetaSoftList false a b m ts =
        Neg.neg <$> alphaBetaNegamaxSoftList (-b) (-a) (-m) (negateTreeList false ts)
  | a, b, m, [] => by
      simp [alphaBetaSoftList, alphaBetaNegamaxSoftList, negateTreeList, DeMorganOrder.neg_neg]
  | a, b, m, t :: ts => by
      simp only [alphaBetaSoftList, alphaBetaNegamaxSoftList, negateTreeList,
        DeMorganOrder.neg_max, DeMorganOrder.neg_neg]
      rw [alphaBetaSoft_true_eq_alphaBetaNegamaxSoft a (min m b) t, neg_map_bind']
      congr 1
      funext v
      have hcond : (-a ≤ max (-m) (-v)) ↔ min m v ≤ a := by
        rw [← DeMorganOrder.neg_min]
        exact DeMorganOrder.neg_le_neg_iff
      by_cases hc : min m v ≤ a
      · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        simp [DeMorganOrder.neg_max, DeMorganOrder.neg_neg]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h)),
          alphaBetaSoftList_false_eq_alphaBetaNegamaxSoftList a b (min m v) ts,
          DeMorganOrder.neg_min]
end

/-! ### The correspondence read from the negated side -/

variable [DeMorganOrder α]

omit [BoundedOrder α] in
/-- **The negated fail-hard search as a two-player search.** In a De Morgan order,
`alphaBetaNegamax a b t = alphaBeta true a b (negateTree false t)` for every window, since
signing a tree twice gives it back. -/
theorem alphaBetaNegamax_eq_alphaBeta_true (a b : α) (t : GameTree α) :
    alphaBetaNegamax a b t = alphaBeta true a b (negateTree false t) := by
  rw [alphaBeta_true_eq_alphaBetaNegamax, negateTree_negateTree]

omit [BoundedOrder α] in
/-- **The negated fail-hard scan as a two-player scan.** In a De Morgan order,
`alphaBetaNegamaxList a b ts = alphaBetaList true a b (negateTreeList true ts)`. -/
theorem alphaBetaNegamaxList_eq_alphaBetaList_true (a b : α) (ts : List (GameTree α)) :
    alphaBetaNegamaxList a b ts = alphaBetaList true a b (negateTreeList true ts) := by
  rw [alphaBetaList_true_eq_alphaBetaNegamaxList, negateTreeList_negateTreeList]

/-- **The negated fail-soft search as a two-player search.** In a bounded De Morgan order,
`alphaBetaNegamaxSoft a b t = alphaBetaSoft true a b (negateTree false t)` for every window. -/
theorem alphaBetaNegamaxSoft_eq_alphaBetaSoft_true (a b : α) (t : GameTree α) :
    alphaBetaNegamaxSoft a b t = alphaBetaSoft true a b (negateTree false t) := by
  rw [alphaBetaSoft_true_eq_alphaBetaNegamaxSoft, negateTree_negateTree]

/-- **The negated fail-soft scan as a two-player scan.** In a bounded De Morgan order,
`alphaBetaNegamaxSoftList a b m ts` is the maximizer's fail-soft scan of
`negateTreeList true ts` with the same window and accumulator. -/
theorem alphaBetaNegamaxSoftList_eq_alphaBetaSoftList_true (a b m : α)
    (ts : List (GameTree α)) :
    alphaBetaNegamaxSoftList a b m ts =
      alphaBetaSoftList true a b m (negateTreeList true ts) := by
  rw [alphaBetaSoftList_true_eq_alphaBetaNegamaxSoftList, negateTreeList_negateTreeList]

end Correspondence

/-! ## Correctness and cost

Everything in this section is a two-player theorem read through the correspondence, so the proofs
are rewrites. That's a real saving rather than a bookkeeping trick, and because the correspondence
is an equality of `TimeM` computations, the same route also delivers the leaf counts. -/

section Correctness

variable [LinearOrder α] [Neg α] [BoundedOrder α] [DeMorganOrder α]

/-- **Fail-soft negated search is correct in Fishburn's sense.** Let $t$ be a game tree over a
bounded De Morgan order and let $a < b$. The value the negated fail-soft search returns for $t$
with window $[a, b]$ satisfies Fishburn's relation for the negamax value of $t$: it's exact
strictly inside the window, an upper bound at or below $a$, and a lower bound at or above $b$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`fishburn_val_ab_neg'`)][nipkow2024alphabeta]. -/
theorem alphaBetaNegamaxSoft_fishburn {a b : α} (t : GameTree α) (h : a < b) :
    Fishburn a b (negamax t) (alphaBetaNegamaxSoft a b t).ret := by
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, negamax_eq_minimax_true]
  exact alphaBetaSoft_fishburn true _ h

/-- **Correctness of the fail-soft negated scan.** Let $ts$ be a list of game trees over a bounded
De Morgan order, and let $\max(m, a) < b$. The negated fail-soft scan of $ts$ with window $[a, b]$
and accumulator $m$ satisfies Fishburn's relation for `negamaxList ts` and the window
$[\max(m, a), b]$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `fishburn_val_ab_neg'`, list
part)][nipkow2024alphabeta]. -/
theorem alphaBetaNegamaxSoftList_fishburn {a b m : α} (ts : List (GameTree α))
    (h : max m a < b) :
    Fishburn (max m a) b (negamaxList ts) (alphaBetaNegamaxSoftList a b m ts).ret := by
  rw [alphaBetaNegamaxSoftList_eq_alphaBetaSoftList_true, negamaxList_eq_minimaxList_true]
  exact alphaBetaSoftList_true_fishburn _ h

/-- **Fail-hard negated search bounds the fail-soft one.** Let $t$ be a game tree over a bounded
De Morgan order and let $a < b$. The fail-hard negated result satisfies Fishburn's relation for
the fail-soft negated result and the window $[a, b]$, so the fail-soft value bounds the negamax
value at least as precisely.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`fishburn_ab'_ab_neg`)][nipkow2024alphabeta]. -/
theorem alphaBetaNegamax_fishburn_alphaBetaNegamaxSoft {a b : α} (t : GameTree α) (h : a < b) :
    Fishburn a b (alphaBetaNegamaxSoft a b t).ret (alphaBetaNegamax a b t).ret := by
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, alphaBetaNegamax_eq_alphaBeta_true]
  exact alphaBeta_fishburn_alphaBetaSoft true _ h

/-- **The fail-hard negated scan bounds the fail-soft scan.** Let $ts$ be a list of game trees over
a bounded De Morgan order, and let $\max(m, a) < b$. The fail-hard negated scan starting at the
effective bound $\max(m, a)$ satisfies Fishburn's relation, for the window $[a, b]$, for the value
of the fail-soft negated scan with window $[a, b]$ and accumulator $m$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `fishburn_ab'_ab_neg`, list
part)][nipkow2024alphabeta]. -/
theorem alphaBetaNegamaxList_fishburn_alphaBetaNegamaxSoftList {a b m : α}
    (ts : List (GameTree α)) (h : max m a < b) :
    Fishburn a b (alphaBetaNegamaxSoftList a b m ts).ret
      (alphaBetaNegamaxList (max m a) b ts).ret := by
  rw [alphaBetaNegamaxSoftList_eq_alphaBetaSoftList_true,
    alphaBetaNegamaxList_eq_alphaBetaList_true]
  exact alphaBetaList_true_fishburn_alphaBetaSoftList _ h

/-- **Fail-hard negated search is correct in Fishburn's sense.** Let $t$ be a game tree over a
bounded De Morgan order and let $a < b$. The value the negated fail-hard search returns for $t$
with window $[a, b]$ satisfies Fishburn's relation for the negamax value of $t$ and that window.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.2, the unnumbered correctness theorem)][nipkow2025functional]. -/
theorem alphaBetaNegamax_fishburn {a b : α} (t : GameTree α) (h : a < b) :
    Fishburn a b (negamax t) (alphaBetaNegamax a b t).ret := by
  rw [alphaBetaNegamax_eq_alphaBeta_true, negamax_eq_minimax_true]
  exact alphaBeta_fishburn true _ h

/-- **Correctness of the fail-hard negated scan.** Let $ts$ be a list of game trees over a bounded
De Morgan order and let $a < b$. The negated fail-hard scan of $ts$ with window $[a, b]$ satisfies
Fishburn's relation for `negamaxList ts` and that window.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.3.2, list part)][nipkow2025functional]. -/
theorem alphaBetaNegamaxList_fishburn {a b : α} (ts : List (GameTree α)) (h : a < b) :
    Fishburn a b (negamaxList ts) (alphaBetaNegamaxList a b ts).ret := by
  rw [alphaBetaNegamaxList_eq_alphaBetaList_true, negamaxList_eq_minimaxList_true]
  exact alphaBetaList_fishburn true _ h

/-- **Fail-soft negated search is exact for a value in the closed window.** Let $t$ be a game tree
over a bounded De Morgan order. If $a \le $ `negamax t` $\le b$, then the negated fail-soft search
with window $[a, b]$ returns the negamax value exactly, even when the window is a single point.
Derived here from the two-player statement. -/
theorem alphaBetaNegamaxSoft_exact {a b : α} {t : GameTree α}
    (ha : a ≤ negamax t) (hb : negamax t ≤ b) :
    (alphaBetaNegamaxSoft a b t).ret = negamax t := by
  rw [negamax_eq_minimax_true] at ha hb
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, negamax_eq_minimax_true]
  exact alphaBetaSoft_exact ha hb

/-- **Fail-soft negated search with the full window returns the negamax value.** Over a bounded
De Morgan order, the negated fail-soft search with window $[\bot, \top]$ returns `negamax t`
exactly, the degenerate order with $\bot = \top$ included. -/
theorem alphaBetaNegamaxSoft_bot_top (t : GameTree α) :
    (alphaBetaNegamaxSoft ⊥ ⊤ t).ret = negamax t :=
  alphaBetaNegamaxSoft_exact bot_le le_top

/-- **Fail-hard negated search with the full window returns the negamax value.** Over a bounded
De Morgan order, `(alphaBetaNegamax ⊥ ⊤ t).ret = negamax t`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_negmax_negmax_cor2`)][nipkow2024alphabeta]. -/
theorem alphaBetaNegamax_bot_top (t : GameTree α) :
    (alphaBetaNegamax ⊥ ⊤ t).ret = negamax t := by
  rw [alphaBetaNegamax_eq_alphaBeta_true, negamax_eq_minimax_true, alphaBeta_bot_top]

/-- **The two negated searches evaluate the same number of leaves.** Let $t$ be a game tree over a
bounded De Morgan order and let $a < b$. Then
`(alphaBetaNegamaxSoft a b t).time = (alphaBetaNegamax a b t).time`, so the sharper fail-soft
result doesn't come from searching more of the tree. The source proves the corresponding statement
about traversed trees (`snd_abtl'_abtl`), which says more than a leaf count does, since an empty
inner node costs nothing; this file doesn't claim that theorem. -/
theorem alphaBetaNegamaxSoft_time_eq_alphaBetaNegamax {a b : α} (t : GameTree α) (h : a < b) :
    (alphaBetaNegamaxSoft a b t).time = (alphaBetaNegamax a b t).time := by
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, alphaBetaNegamax_eq_alphaBeta_true]
  exact alphaBetaSoft_time_eq_alphaBeta true _ h

/-- **Narrowing the window can only make a negated fail-soft result less precise.** Let $t$ be a
game tree over a bounded De Morgan order, and let $a < b$ with the second window around the first,
$a' \le a$ and $b \le b'$. Then the narrow-window negated fail-soft result satisfies Fishburn's
relation for the wide-window result and the narrow window. Derived here from the two-player
Lemma 27.6. -/
theorem alphaBetaNegamaxSoft_fishburn_windows {a b a' b' : α} (t : GameTree α)
    (h : a < b) (ha : a' ≤ a) (hb : b ≤ b') :
    Fishburn a b (alphaBetaNegamaxSoft a' b' t).ret (alphaBetaNegamaxSoft a b t).ret := by
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, alphaBetaNegamaxSoft_eq_alphaBetaSoft_true]
  exact alphaBetaSoft_fishburn_windows true _ h ha hb

/-- **A narrower window for the negated fail-soft search evaluates no more leaves.** Let $t$ be a
game tree over a bounded De Morgan order, and let $a < b$ with $a' \le a$ and $b \le b'$. Then
`(alphaBetaNegamaxSoft a b t).time ≤ (alphaBetaNegamaxSoft a' b' t).time`, which is what a caller
remembering bounds buys by narrowing. Derived here. -/
theorem alphaBetaNegamaxSoft_time_le_time_of_windows {a b a' b' : α} (t : GameTree α)
    (h : a < b) (ha : a' ≤ a) (hb : b ≤ b') :
    (alphaBetaNegamaxSoft a b t).time ≤ (alphaBetaNegamaxSoft a' b' t).time := by
  rw [alphaBetaNegamaxSoft_eq_alphaBetaSoft_true, alphaBetaNegamaxSoft_eq_alphaBetaSoft_true]
  exact alphaBetaSoft_time_le_time_of_windows true _ h ha hb

end Correctness

end Cslib.Algorithms.Lean.AlphaBeta
