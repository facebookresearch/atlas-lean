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

public import CSLibExt.Algorithms.Lean.GameTree.AlphaBeta

/-!
# Fail-soft alpha-beta pruning and Fishburn's relation

The `alphaBeta` of `CSLibExt.Algorithms.Lean.GameTree.AlphaBeta` is the fail-hard variant of
alpha-beta pruning. Its scan carries no value apart from the window, so a maximizer all of whose
children come in below `a` returns `a`, although the search saw how far below `a` they came in.
`alphaBetaSoft` keeps that information: the scan `alphaBetaSoftList` takes an extra accumulator
`m`, the best value seen so far, which starts at `⊥` for the maximizer and at `⊤` for the
minimizer and is what an exhausted scan returns. Both searches run on the same `GameTree`, with
the same `Bool` player (`true` for the maximizer) and the same `TimeM` cost of one unit per leaf
evaluated, so their values and their costs can be compared directly.

Correctness is stated through `Fishburn a b v r`, which says that a result `r` for a value `v` is
exact when it lands strictly inside the window and bounds `v` when it lands outside. That is
stronger than the clamped agreement of `alphaBeta_spec`, and it's the form a transposition table
needs, since a result outside its window is still a usable bound. The main results are:

* `alphaBetaSoft_fishburn`: for `a < b`, fail-soft search satisfies Fishburn's relation for the
  minimax value (Theorem 27.2), with `alphaBetaSoft_exact` giving exactness whenever the minimax
  value lies in the closed window, a single-point window included.
* `alphaBeta_fishburn_alphaBetaSoft`: the existing fail-hard result satisfies Fishburn's relation
  for the fail-soft result, so fail-soft is at least as precise (Theorem 27.3). Transitivity then
  gives `alphaBeta_fishburn`, Fishburn correctness for `alphaBeta` itself (Theorem 27.1).
* `alphaBetaSoft_fishburn_windows`: narrowing the window can only make a fail-soft result less
  precise (Lemma 27.6), and `Fishburn.of_narrowed` says a search of a window narrowed by valid
  bounds still answers the original window.

The list companions in each case quantify over the accumulator, because that's the form the
induction needs and the form a caller scanning children itself will want. The book prints the
maximizing halves of Theorems 27.2 and 27.3 and of Lemma 27.6; the Archive entry proves the duals
as well, and so does this file.

## Cost

A sharper result doesn't come from evaluating more leaves: for `a < b`,
`alphaBetaSoft_time_eq_alphaBeta` says the two searches evaluate exactly as many leaves as each
other, and `alphaBetaSoft_time_le_time_of_windows` says narrowing the window never evaluates more.
Both are derived here. Nipkow, who has no cost monad, proves the corresponding statements about
the traversed trees themselves (Theorems 27.4 and 27.5); leaf counts say less, since an empty
inner node costs nothing and doesn't show up in a count, so this file doesn't claim those theorems.
Unconditionally, `alphaBetaSoft_time_le` bounds the cost by the number of leaves. That bound also
covers crossed windows, where the time equality fails: with `b ≤ a` the fail-hard scan stops after
its first child, while the fail-soft accumulator may not have reached `b` yet.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.2)][nipkow2025functional]
* [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
  `Alpha_Beta_Linear.thy`)][nipkow2024alphabeta]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

/-- Linear-order case analysis, in the role the Isabelle source gives to automation: once the
induction hypotheses and the cutoff case are in context, nothing is left in most cases but order
reasoning, and `grind` needs these three facts to reach it. -/
local macro "order_grind" : tactic =>
  `(tactic| grind [lt_of_le_of_ne, le_antisymm, lt_trichotomy])

variable {α : Type u} [LinearOrder α]

/-! ## Fishburn's relation -/

/-- **Fishburn's relation.** Let $a$, $b$, $v$ and $r$ lie in a linear order. `Fishburn a b v r`
says that $r$ approximates $v$ for the window $[a, b]$ in three clauses: if $r \le a$ then
$v \le r$, so $r$ is an upper bound for $v$; if $a < r < b$ then $r = v$; and if $b \le r$ then
$r \le v$, so $r$ is a lower bound for $v$. The clauses don't presuppose $a < b$, although they're
only useful when the window isn't empty.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.3, (27.6))][nipkow2025functional]. -/
def Fishburn (a b v r : α) : Prop :=
  (r ≤ a → v ≤ r) ∧ (a < r ∧ r < b → r = v) ∧ (b ≤ r → r ≤ v)

/-- Fishburn's relation is decidable, since a linear order decides its three clauses. -/
instance instDecidableFishburn (a b v r : α) : Decidable (Fishburn a b v r) := by
  unfold Fishburn; infer_instance

/-- **Window bounds.** Let $a$, $b$, $v$ and $r$ lie in a linear order. `WindowBounds a b v r`
says that $r$ respects whichever ends of the window $[a, b]$ the value $v$ respects: if $a \le v$
then $a \le r$, and if $v \le b$ then $r \le b$. It's weaker than Fishburn's relation, and unlike
that relation it stays informative when $a = b$, which is what exactness for a single-point window
needs.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`lb_ub`)][nipkow2024alphabeta]. -/
def WindowBounds (a b v r : α) : Prop :=
  (a ≤ v → a ≤ r) ∧ (v ≤ b → r ≤ b)

/-- The window-bounds relation is decidable, since a linear order decides both clauses. -/
instance instDecidableWindowBounds (a b v r : α) : Decidable (WindowBounds a b v r) := by
  unfold WindowBounds; infer_instance

/-- **Fishburn's relation as two inequalities.** For values $a < b$ in a linear order, $r$
satisfies Fishburn's relation for $v$ and the window $[a, b]$ exactly when
$\min(v, b) \le r \le \max(v, a)$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.6, Exercise 27.3)][nipkow2025functional]. -/
theorem fishburn_iff {a b v r : α} (h : a < b) :
    Fishburn a b v r ↔ min v b ≤ r ∧ r ≤ max v a := by
  unfold Fishburn; order_grind

/-- **A value satisfies Fishburn's relation for itself.** For all $a$, $b$ and $v$ in a linear
order, `Fishburn a b v v` holds, with no assumption on the window. -/
theorem Fishburn.refl {a b v : α} : Fishburn a b v v := by
  unfold Fishburn; order_grind

/-- **Fishburn's relation is transitive at a fixed window.** If $y$ satisfies Fishburn's relation
for $x$ and $z$ satisfies it for $y$, both for the window $[a, b]$ in a linear order, then $z$
satisfies it for $x$. This is what turns Theorem 27.3 into Fishburn correctness for the fail-hard
search.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`trans_fishburn`)][nipkow2024alphabeta]. -/
theorem Fishburn.trans {a b x y z : α} (h₁ : Fishburn a b x y) (h₂ : Fishburn a b y z) :
    Fishburn a b x z := by
  unfold Fishburn at *; order_grind

/-- **A Fishburn result above the lower end is a lower bound.** Let $r$ satisfy Fishburn's
relation for $v$ and the window $[a, b]$ in a linear order. If $a < r$ then $r \le v$, so a caller
may store $r$ as a lower bound for $v$; the statement needs no assumption on the window. -/
theorem Fishburn.le_value {a b v r : α} (hf : Fishburn a b v r) (h : a < r) : r ≤ v := by
  unfold Fishburn at hf; order_grind

/-- **A Fishburn result below the upper end is an upper bound.** Let $r$ satisfy Fishburn's
relation for $v$ and the window $[a, b]$ in a linear order. If $r < b$ then $v \le r$, so a caller
may store $r$ as an upper bound for $v$; the statement needs no assumption on the window. -/
theorem Fishburn.value_le {a b v r : α} (hf : Fishburn a b v r) (h : r < b) : v ≤ r := by
  unfold Fishburn at hf; order_grind

/-- **A Fishburn result for a value in the closed window is exact.** If $a \le v \le b$ in a
linear order and $r$ satisfies Fishburn's relation for $v$ and the window $[a, b]$, then $r = v$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`fishburn_exact`)][nipkow2024alphabeta]. -/
theorem Fishburn.eq_of_le_of_le {a b v r : α} (ha : a ≤ v) (hb : v ≤ b)
    (hf : Fishburn a b v r) : r = v := by
  unfold Fishburn at hf; order_grind

/-- **Fishburn's relation implies clamped agreement.** For $a < b$ in a linear order, if $r$
satisfies Fishburn's relation for $v$ and the window $[a, b]$, then clamping both to that window
gives the same value, $\max(a, \min(b, r)) = \max(a, \min(b, v))$. The converse fails, since
clamping can't tell how far outside the window a result fell. Derived here, as the bridge to the
form `alphaBeta_spec` uses. -/
theorem Fishburn.clamp_eq {a b v r : α} (h : a < b) (hf : Fishburn a b v r) :
    max a (min b r) = max a (min b v) := by
  unfold Fishburn at hf; order_grind

/-- **Fishburn's relation implies the window bounds.** If $r$ satisfies Fishburn's relation for
$v$ and the window $[a, b]$ in a linear order, then `WindowBounds a b v r` holds, with no
assumption on the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, the unnamed lemma after
`lb_ub`)][nipkow2024alphabeta]. -/
theorem Fishburn.windowBounds {a b v r : α} (hf : Fishburn a b v r) : WindowBounds a b v r := by
  unfold Fishburn WindowBounds at *; order_grind

/-- **Searching a window narrowed by valid bounds answers the original window.** Let $lo \le v
\le hi$ in a linear order, so $lo$ and $hi$ are bounds a caller may already know, and let $r$
satisfy Fishburn's relation for $v$ and the narrowed window $[\max(a, lo), \min(b, hi)]$. Then $r$
satisfies Fishburn's relation for $v$ and the original window $[a, b]$ too. Derived here in this
two-sided form; the book argues the two one-sided versions for a remembered previous call.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
theorem Fishburn.of_narrowed {a b v r lo hi : α} (hlo : lo ≤ v) (hhi : v ≤ hi)
    (hf : Fishburn (max a lo) (min b hi) v r) : Fishburn a b v r := by
  unfold Fishburn at *; order_grind

/-! ## The fail-soft search -/

variable [BoundedOrder α]

mutual
/-- **Fail-soft alpha-beta pruning.** Let values lie in a bounded linear order and let $p$ be the
player to move, `true` for the maximizer. Fail-soft alpha-beta pruning with window $[a, b]$
returns the value of a leaf at a cost of one unit, and on an inner node runs the fail-soft scan of
its children for $p$ with window $[a, b]$, starting the accumulator at $\bot$ for the maximizer
and at $\top$ for the minimizer.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4)][nipkow2025functional]. -/
def alphaBetaSoft : Bool → α → α → GameTree α → TimeM ℕ α
  | _, _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | true, a, b, .node ts => alphaBetaSoftList true a b ⊥ ts
  | false, a, b, .node ts => alphaBetaSoftList false a b ⊤ ts

/-- **Fail-soft scan of the children.** Given the player $p$ to move, a window $[a, b]$, an
accumulator $m$ holding the best value seen so far, and a list of game trees over a bounded linear
order, the scan runs fail-soft search for the other player on the children in order. The maximizer
searches each child with window $[\max(m, a), b]$, replaces $m$ by $\max(m, v)$, where $v$ is the
child's returned value, and stops as soon as $b \le m$; the minimizer searches with
$[a, \min(m, b)]$, replaces $m$ by $\min(m, v)$, and stops as soon as $m \le a$. Either way the
scan returns the accumulator itself, $m$ for an empty list, rather than an end of the window.
That's the whole difference from `alphaBetaList`. The cost is the total cost of the children
evaluated.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4)][nipkow2025functional]. -/
def alphaBetaSoftList : Bool → α → α → α → List (GameTree α) → TimeM ℕ α
  | _, _, _, m, [] => pure m
  | true, a, b, m, t :: ts => do
      let v ← alphaBetaSoft false (max m a) b t
      let m' := max m v
      if b ≤ m' then pure m' else alphaBetaSoftList true a b m' ts
  | false, a, b, m, t :: ts => do
      let v ← alphaBetaSoft true a (min m b) t
      let m' := min m v
      if m' ≤ a then pure m' else alphaBetaSoftList false a b m' ts
end

/-- **The maximizer's fail-soft scan never goes below its accumulator.** For all values $a$, $b$
and $m$ in a bounded linear order and every list of game trees, the value returned by the
fail-soft scan for the maximizer with window $[a, b]$ and accumulator $m$ is at least $m$, with no
assumption on the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_maxs'_ge_a`)][nipkow2024alphabeta]. -/
theorem le_alphaBetaSoftList_true (a b m : α) :
    ∀ ts : List (GameTree α), m ≤ (alphaBetaSoftList true a b m ts).ret
  | [] => le_refl m
  | t :: ts => by
      simp only [alphaBetaSoftList, TimeM.ret_bind]
      split_ifs
      · exact le_max_left _ _
      · exact (le_max_left m _).trans (le_alphaBetaSoftList_true a b _ ts)

/-- **The minimizer's fail-soft scan never goes above its accumulator.** For all values $a$, $b$
and $m$ in a bounded linear order and every list of game trees, the value returned by the
fail-soft scan for the minimizer with window $[a, b]$ and accumulator $m$ is at most $m$, with no
assumption on the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_mins'_le_a`)][nipkow2024alphabeta]. -/
theorem alphaBetaSoftList_false_le (a b m : α) :
    ∀ ts : List (GameTree α), (alphaBetaSoftList false a b m ts).ret ≤ m
  | [] => le_refl m
  | t :: ts => by
      simp only [alphaBetaSoftList, TimeM.ret_bind]
      split_ifs
      · exact min_le_left _ _
      · exact (alphaBetaSoftList_false_le a b _ ts).trans (min_le_left m _)

mutual
/-- **Fail-soft search evaluates at most as many leaves as the tree has.** For either player $p$,
all values $a$ and $b$ in a bounded linear order, and every game tree $t$, fail-soft alpha-beta
pruning run on $t$ for $p$ with window $[a, b]$ evaluates at most `leaves t` leaves, each leaf
evaluation costing one unit. The bound needs no assumption on the window. Derived here, since the
source has no cost monad. -/
theorem alphaBetaSoft_time_le : ∀ (p : Bool) (a b : α) (t : GameTree α),
    (alphaBetaSoft p a b t).time ≤ leaves t
  | _, _, _, .leaf x => by simp [alphaBetaSoft, leaves]
  | true, a, b, .node ts => by
      simp only [alphaBetaSoft, leaves]; exact alphaBetaSoftList_time_le true a b ⊥ ts
  | false, a, b, .node ts => by
      simp only [alphaBetaSoft, leaves]; exact alphaBetaSoftList_time_le false a b ⊤ ts

/-- **Cost of the fail-soft scan.** For either player $p$, all values $a$, $b$ and $m$ in a
bounded linear order, and every list $ts$ of game trees, the fail-soft scan of $ts$ for $p$ with
window $[a, b]$ and accumulator $m$ evaluates at most as many leaves as the trees in $ts$ have in
total. Derived here. -/
theorem alphaBetaSoftList_time_le : ∀ (p : Bool) (a b m : α) (ts : List (GameTree α)),
    (alphaBetaSoftList p a b m ts).time ≤ leavesList ts
  | _, _, _, _, [] => by simp [alphaBetaSoftList, leavesList]
  | true, a, b, m, t :: ts => by
      have h1 := alphaBetaSoft_time_le false (max m a) b t
      have h2 := alphaBetaSoftList_time_le true a b
        (max m (alphaBetaSoft false (max m a) b t).ret) ts
      simp only [alphaBetaSoftList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
  | false, a, b, m, t :: ts => by
      have h1 := alphaBetaSoft_time_le true a (min m b) t
      have h2 := alphaBetaSoftList_time_le false a b
        (min m (alphaBetaSoft true a (min m b) t).ret) ts
      simp only [alphaBetaSoftList, leavesList, TimeM.time_bind]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
end

/-! ## Correctness -/

mutual
/-- **Fail-soft alpha-beta is correct in Fishburn's sense (Theorem 27.2).** Let $t$ be a game
tree over a bounded linear order, $p$ the player to move, and $a < b$. The value fail-soft search
returns for $t$ with window $[a, b]$ satisfies Fishburn's relation for the minimax value of $t$
and that window: it's exact strictly inside the window, an upper bound at or below $a$, and a
lower bound at or above $b$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4, Theorem 27.2)][nipkow2025functional]. -/
theorem alphaBetaSoft_fishburn : ∀ (p : Bool) {a b : α} (t : GameTree α), a < b →
    Fishburn a b (minimax p t) (alphaBetaSoft p a b t).ret
  | _, _, _, .leaf x, _ => by simp [alphaBetaSoft, minimax, Fishburn]
  | true, a, b, .node ts, h => by
      simp only [alphaBetaSoft, minimax]
      have := alphaBetaSoftList_true_fishburn (a := a) (b := b) (m := (⊥ : α)) ts
        (by simpa using h)
      simpa using this
  | false, a, b, .node ts, h => by
      simp only [alphaBetaSoft, minimax]
      have := alphaBetaSoftList_false_fishburn (a := a) (b := b) (m := (⊤ : α)) ts
        (by simpa using h)
      simpa using this

/-- **Correctness of the maximizer's fail-soft scan.** Let $ts$ be a list of game trees over a
bounded linear order, and let values $a$, $b$ and $m$ satisfy $\max(m, a) < b$. The value the
fail-soft scan for the maximizer returns, with window $[a, b]$ and accumulator $m$, satisfies
Fishburn's relation for `minimaxList true ts` and the window $[\max(m, a), b]$, in which the
accumulator has taken over the role of the lower end whenever it's the larger of the two.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4, Theorem 27.2, list part)][nipkow2025functional]. -/
theorem alphaBetaSoftList_true_fishburn {a b m : α} :
    ∀ (ts : List (GameTree α)), max m a < b →
      Fishburn (max m a) b (minimaxList true ts) (alphaBetaSoftList true a b m ts).ret
  | [], h => by
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBetaSoft_fishburn false t h
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_bind]
      by_cases hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hstop]; unfold Fishburn at *; order_grind
      · rw [ite_eq_right hstop]
        have hts := alphaBetaSoftList_true_fishburn (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) ts (by order_grind)
        have hge := le_alphaBetaSoftList_true a b
          (max m (alphaBetaSoft false (max m a) b t).ret) ts
        unfold Fishburn at *; order_grind

/-- **Correctness of the minimizer's fail-soft scan.** Let $ts$ be a list of game trees over a
bounded linear order, and let values $a$, $b$ and $m$ satisfy $a < \min(m, b)$. The value the
fail-soft scan for the minimizer returns, with window $[a, b]$ and accumulator $m$, satisfies
Fishburn's relation for `minimaxList false ts` and the window $[a, \min(m, b)]$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `fishburn_val_ab'`, minimizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaSoftList_false_fishburn {a b m : α} :
    ∀ (ts : List (GameTree α)), a < min m b →
      Fishburn a (min m b) (minimaxList false ts) (alphaBetaSoftList false a b m ts).ret
  | [], h => by
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBetaSoft_fishburn true t h
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_bind]
      by_cases hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a
      · rw [ite_eq_left hstop]; unfold Fishburn at *; order_grind
      · rw [ite_eq_right hstop]
        have hts := alphaBetaSoftList_false_fishburn (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) ts (by order_grind)
        have hle := alphaBetaSoftList_false_le a b
          (min m (alphaBetaSoft true a (min m b) t).ret) ts
        unfold Fishburn at *; order_grind
end

mutual
/-- **The bound consequences of a fail-soft search.** Let $t$ be a game tree over a bounded
linear order, $p$ the player to move, and $a \le b$, so the window may be a single point. Then
`WindowBounds a b (minimax p t) (alphaBetaSoft p a b t).ret` holds: a minimax value at or above
$a$ gives a result at or above $a$, and one at or below $b$ gives a result at or below $b$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_max'_lb_ub`)][nipkow2024alphabeta]. -/
theorem alphaBetaSoft_windowBounds : ∀ (p : Bool) {a b : α} (t : GameTree α), a ≤ b →
    WindowBounds a b (minimax p t) (alphaBetaSoft p a b t).ret
  | _, _, _, .leaf x, _ => by simp [alphaBetaSoft, minimax, WindowBounds]
  | true, a, b, .node ts, h => by
      simp only [alphaBetaSoft, minimax]
      have := alphaBetaSoftList_true_windowBounds (a := a) (b := b) (m := (⊥ : α)) ts h
      simpa using this
  | false, a, b, .node ts, h => by
      simp only [alphaBetaSoft, minimax]
      have := alphaBetaSoftList_false_windowBounds (a := a) (b := b) (m := (⊤ : α)) ts h
      simpa using this

/-- **The bound consequences of the maximizer's fail-soft scan.** Let $ts$ be a list of game trees
over a bounded linear order, let $a \le b$, and let $m$ be any accumulator, inside the window or
not. Then the scan's result satisfies `WindowBounds a b` for
$\max(m, $ `minimaxList true ts` $)$, the value the accumulator and the children make together.
When $m$ starts above $b$ the scan stops at once, and the clause that could have failed is
vacuous.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `ab_max'_lb_ub`, maximizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaSoftList_true_windowBounds {a b m : α} :
    ∀ (ts : List (GameTree α)), a ≤ b →
      WindowBounds a b (max m (minimaxList true ts)) (alphaBetaSoftList true a b m ts).ret
  | [], _ => by simp [alphaBetaSoftList, minimaxList, WindowBounds]
  | t :: ts, h => by
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_bind]
      by_cases hm : m ≤ b
      · have ht := alphaBetaSoft_windowBounds false t (a := max m a) (b := b) (by order_grind)
        have hts := alphaBetaSoftList_true_windowBounds (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) ts h
        split_ifs <;> unfold WindowBounds at * <;> order_grind
      · have hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret := by order_grind
        rw [ite_eq_left hstop]
        unfold WindowBounds; order_grind

/-- **The bound consequences of the minimizer's fail-soft scan.** Let $ts$ be a list of game trees
over a bounded linear order, let $a \le b$, and let $m$ be any accumulator. Then the scan's result
satisfies `WindowBounds a b` for $\min(m, $ `minimaxList false ts` $)$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `ab_max'_lb_ub`, minimizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaSoftList_false_windowBounds {a b m : α} :
    ∀ (ts : List (GameTree α)), a ≤ b →
      WindowBounds a b (min m (minimaxList false ts)) (alphaBetaSoftList false a b m ts).ret
  | [], _ => by simp [alphaBetaSoftList, minimaxList, WindowBounds]
  | t :: ts, h => by
      simp only [alphaBetaSoftList, minimaxList, TimeM.ret_bind]
      by_cases hm : a ≤ m
      · have ht := alphaBetaSoft_windowBounds true t (a := a) (b := min m b) (by order_grind)
        have hts := alphaBetaSoftList_false_windowBounds (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) ts h
        split_ifs <;> unfold WindowBounds at * <;> order_grind
      · have hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a := by order_grind
        rw [ite_eq_left hstop]
        unfold WindowBounds; order_grind
end

/-- **Fail-soft search is exact for a value in the closed window.** Let $t$ be a game tree over a
bounded linear order and $p$ the player to move. If $a \le $ `minimax p t` $\le b$, then fail-soft
search with window $[a, b]$ returns the minimax value exactly, even when the window is a single
point. The source states the maximizer; the proof here gives both players.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`ab_max'_exact`)][nipkow2024alphabeta]. -/
theorem alphaBetaSoft_exact {p : Bool} {a b : α} {t : GameTree α}
    (ha : a ≤ minimax p t) (hb : minimax p t ≤ b) :
    (alphaBetaSoft p a b t).ret = minimax p t := by
  by_cases hab : a < b
  · exact Fishburn.eq_of_le_of_le ha hb (alphaBetaSoft_fishburn p t hab)
  · have h := alphaBetaSoft_windowBounds p t (ha.trans hb)
    unfold WindowBounds at h; order_grind

/-- **Fail-soft search with the full window returns the minimax value.** Let $t$ be a game tree
over a bounded linear order. For either player $p$, fail-soft search with window $[\bot, \top]$
returns exactly `minimax p t`, the degenerate order with $\bot = \top$ included. -/
theorem alphaBetaSoft_bot_top (p : Bool) (t : GameTree α) :
    (alphaBetaSoft p ⊥ ⊤ t).ret = minimax p t :=
  alphaBetaSoft_exact bot_le le_top

/-! ## Fail-hard bounds fail-soft

Two order facts carry the comparison, and the cost equality below reuses them. When a child makes
the fail-soft scan stop, the fail-hard scan stops there too; when it doesn't, both scans move on
with the same effective bound. Searching the same leaves and stopping at the same child are one fact
seen twice. -/

omit [BoundedOrder α] in
private theorem max_stop_of_fishburn {a b m s h : α}
    (hf : Fishburn (max m a) b s h) (hstop : b ≤ max m s) :
    b ≤ max (max m a) h := by
  unfold Fishburn at hf; order_grind

omit [BoundedOrder α] in
private theorem max_continue_of_fishburn {a b m s h : α} (hab : max m a < b)
    (hf : Fishburn (max m a) b s h) (hnot : ¬b ≤ max m s) :
    ¬b ≤ max (max m a) h ∧ max (max m s) a = max (max m a) h := by
  unfold Fishburn at hf; constructor <;> order_grind

omit [BoundedOrder α] in
private theorem min_stop_of_fishburn {a b m s h : α}
    (hf : Fishburn a (min m b) s h) (hstop : min m s ≤ a) :
    min (min m b) h ≤ a := by
  unfold Fishburn at hf; order_grind

omit [BoundedOrder α] in
private theorem min_continue_of_fishburn {a b m s h : α} (hab : a < min m b)
    (hf : Fishburn a (min m b) s h) (hnot : ¬min m s ≤ a) :
    ¬min (min m b) h ≤ a ∧ min (min m s) b = min (min m b) h := by
  unfold Fishburn at hf; constructor <;> order_grind

mutual
/-- **Fail-hard bounds fail-soft (Theorem 27.3).** Let $t$ be a game tree over a bounded linear
order, $p$ the player to move, and $a < b$. The existing fail-hard result `(alphaBeta p a b t).ret`
satisfies Fishburn's relation for the fail-soft result `(alphaBetaSoft p a b t).ret` and the window
$[a, b]$, with the fail-soft value standing where the true value stands in the relation. Inside
the window the two results coincide, and outside it the fail-hard one never goes past the fail-soft
one, so fail-soft bounds the minimax value at least as precisely. This is also the bridge to the
existing search: `alphaBeta` needs no second definition to be recognised as the fail-hard variant.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4, Theorem 27.3)][nipkow2025functional]. -/
theorem alphaBeta_fishburn_alphaBetaSoft : ∀ (p : Bool) {a b : α} (t : GameTree α), a < b →
    Fishburn a b (alphaBetaSoft p a b t).ret (alphaBeta p a b t).ret
  | _, _, _, .leaf x, _ => by simp [alphaBetaSoft, alphaBeta, Fishburn]
  | true, a, b, .node ts, h => by
      simp only [alphaBetaSoft, alphaBeta]
      have := alphaBetaList_true_fishburn_alphaBetaSoftList (a := a) (b := b) (m := (⊥ : α)) ts
        (by simpa using h)
      simpa using this
  | false, a, b, .node ts, h => by
      simp only [alphaBetaSoft, alphaBeta]
      have := alphaBetaList_false_fishburn_alphaBetaSoftList (a := a) (b := b) (m := (⊤ : α)) ts
        (by simpa using h)
      simpa using this

/-- **The maximizer's fail-hard scan bounds the fail-soft scan.** Let $ts$ be a list of game trees
over a bounded linear order, and let $\max(m, a) < b$. The fail-hard scan starting at the effective
bound $\max(m, a)$ satisfies Fishburn's relation, for the window $[a, b]$, for the value of the
fail-soft scan with window $[a, b]$ and accumulator $m$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4, Theorem 27.3, list part)][nipkow2025functional]. -/
theorem alphaBetaList_true_fishburn_alphaBetaSoftList {a b m : α} :
    ∀ (ts : List (GameTree α)), max m a < b →
      Fishburn a b (alphaBetaSoftList true a b m ts).ret (alphaBetaList true (max m a) b ts).ret
  | [], h => by
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBeta_fishburn_alphaBetaSoft false t h
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.ret_bind]
      by_cases hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hstop, ite_eq_left (max_stop_of_fishburn ht hstop)]
        unfold Fishburn at *; order_grind
      · obtain ⟨hnot, heq⟩ := max_continue_of_fishburn h ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaList_true_fishburn_alphaBetaSoftList (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) ts (by order_grind)
        rwa [heq] at hrec

/-- **The minimizer's fail-hard scan bounds the fail-soft scan.** Let $ts$ be a list of game trees
over a bounded linear order, and let $a < \min(m, b)$. The fail-hard scan starting at the effective
bound $\min(m, b)$ satisfies Fishburn's relation, for the window $[a, b]$, for the value of the
fail-soft scan with window $[a, b]$ and accumulator $m$. The Archive statement carries a further
$a < m$, which $a < \min(m, b)$ already gives, so it isn't repeated here.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`, `fishburn_ab'_ab`, minimizing
list part)][nipkow2024alphabeta]. -/
theorem alphaBetaList_false_fishburn_alphaBetaSoftList {a b m : α} :
    ∀ (ts : List (GameTree α)), a < min m b →
      Fishburn a b (alphaBetaSoftList false a b m ts).ret (alphaBetaList false a (min m b) ts).ret
  | [], h => by
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h => by
      have ht := alphaBeta_fishburn_alphaBetaSoft true t h
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.ret_bind]
      by_cases hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a
      · rw [ite_eq_left hstop, ite_eq_left (min_stop_of_fishburn ht hstop)]
        unfold Fishburn at *; order_grind
      · obtain ⟨hnot, heq⟩ := min_continue_of_fishburn h ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaList_false_fishburn_alphaBetaSoftList (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) ts (by order_grind)
        rwa [heq] at hrec
end

/-- **The fail-hard search is correct in Fishburn's sense (Theorem 27.1).** Let $t$ be a game tree
over a bounded linear order, $p$ the player to move, and $a < b$. Then `(alphaBeta p a b t).ret`
satisfies Fishburn's relation for the minimax value of $t$ and the window $[a, b]$. The proof goes
through fail-soft search and Theorem 27.3 rather than repeating the induction, and the result
strengthens `alphaBeta_spec` for a nonempty window, since it says how far outside the window the
result may fall.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.3, Theorem 27.1)][nipkow2025functional]. -/
theorem alphaBeta_fishburn (p : Bool) {a b : α} (t : GameTree α) (h : a < b) :
    Fishburn a b (minimax p t) (alphaBeta p a b t).ret :=
  (alphaBetaSoft_fishburn p t h).trans (alphaBeta_fishburn_alphaBetaSoft p t h)

/-- **The fail-hard scan is correct in Fishburn's sense.** Let $ts$ be a list of game trees over a
bounded linear order, $p$ the player to move, and $a < b$. Then `(alphaBetaList p a b ts).ret`
satisfies Fishburn's relation for `minimaxList p ts` and the window $[a, b]$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.3, Theorem 27.1, list parts)][nipkow2025functional]. -/
theorem alphaBetaList_fishburn (p : Bool) {a b : α} (ts : List (GameTree α)) (h : a < b) :
    Fishburn a b (minimaxList p ts) (alphaBetaList p a b ts).ret := by
  cases p with
  | true =>
      have h1 := alphaBetaSoftList_true_fishburn (a := a) (b := b) (m := (⊥ : α)) ts
        (by simpa using h)
      have h2 := alphaBetaList_true_fishburn_alphaBetaSoftList (a := a) (b := b) (m := (⊥ : α))
        ts (by simpa using h)
      simp only [max_eq_right bot_le] at h1 h2
      exact h1.trans h2
  | false =>
      have h1 := alphaBetaSoftList_false_fishburn (a := a) (b := b) (m := (⊤ : α)) ts
        (by simpa using h)
      have h2 := alphaBetaList_false_fishburn_alphaBetaSoftList (a := a) (b := b) (m := (⊤ : α))
        ts (by simpa using h)
      simp only [min_eq_right le_top] at h1 h2
      exact h1.trans h2

mutual
/-- **Fail-soft and fail-hard search evaluate the same number of leaves.** Let $t$ be a game tree
over a bounded linear order, $p$ the player to move, and $a < b$. Then
`(alphaBetaSoft p a b t).time = (alphaBeta p a b t).time`, so the sharper fail-soft result doesn't
come from searching more of the tree. Derived here: Theorem 27.4 of the source says the traversed
trees are equal, which is stronger than a leaf count, since empty inner nodes cost nothing. -/
theorem alphaBetaSoft_time_eq_alphaBeta : ∀ (p : Bool) {a b : α} (t : GameTree α), a < b →
    (alphaBetaSoft p a b t).time = (alphaBeta p a b t).time
  | _, _, _, .leaf x, _ => by simp [alphaBetaSoft, alphaBeta]
  | true, a, b, .node ts, h => by
      simp only [alphaBetaSoft, alphaBeta]
      have := alphaBetaSoftList_true_time_eq_alphaBetaList (a := a) (b := b) (m := (⊥ : α)) ts
        (by simpa using h)
      simpa using this
  | false, a, b, .node ts, h => by
      simp only [alphaBetaSoft, alphaBeta]
      have := alphaBetaSoftList_false_time_eq_alphaBetaList (a := a) (b := b) (m := (⊤ : α)) ts
        (by simpa using h)
      simpa using this

/-- **The maximizer's two scans evaluate the same number of leaves.** Let $ts$ be a list of game
trees over a bounded linear order, and let $\max(m, a) < b$. The fail-soft scan with window
$[a, b]$ and accumulator $m$ evaluates exactly as many leaves as the fail-hard scan starting at
$\max(m, a)$. Derived here. -/
theorem alphaBetaSoftList_true_time_eq_alphaBetaList {a b m : α} :
    ∀ (ts : List (GameTree α)), max m a < b →
      (alphaBetaSoftList true a b m ts).time = (alphaBetaList true (max m a) b ts).time
  | [], _ => by simp [alphaBetaSoftList, alphaBetaList]
  | t :: ts, h => by
      have ht := alphaBeta_fishburn_alphaBetaSoft false t h
      have htime := alphaBetaSoft_time_eq_alphaBeta false t h
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.time_bind]
      by_cases hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hstop, ite_eq_left (max_stop_of_fishburn ht hstop)]
        simp [htime]
      · obtain ⟨hnot, heq⟩ := max_continue_of_fishburn h ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_true_time_eq_alphaBetaList (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) ts (by order_grind)
        rw [heq] at hrec
        omega

/-- **The minimizer's two scans evaluate the same number of leaves.** Let $ts$ be a list of game
trees over a bounded linear order, and let $a < \min(m, b)$. The fail-soft scan with window
$[a, b]$ and accumulator $m$ evaluates exactly as many leaves as the fail-hard scan starting at
$\min(m, b)$. Derived here. -/
theorem alphaBetaSoftList_false_time_eq_alphaBetaList {a b m : α} :
    ∀ (ts : List (GameTree α)), a < min m b →
      (alphaBetaSoftList false a b m ts).time = (alphaBetaList false a (min m b) ts).time
  | [], _ => by simp [alphaBetaSoftList, alphaBetaList]
  | t :: ts, h => by
      have ht := alphaBeta_fishburn_alphaBetaSoft true t h
      have htime := alphaBetaSoft_time_eq_alphaBeta true t h
      simp only [alphaBetaSoftList, alphaBetaList, TimeM.time_bind]
      by_cases hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a
      · rw [ite_eq_left hstop, ite_eq_left (min_stop_of_fishburn ht hstop)]
        simp [htime]
      · obtain ⟨hnot, heq⟩ := min_continue_of_fishburn h ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_false_time_eq_alphaBetaList (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) ts (by order_grind)
        rw [heq] at hrec
        omega
end

/-! ## Narrower windows

A result outside its window is still a bound, so a caller that remembers it can narrow the window
of a later search of the same position. Narrowing costs precision and buys search space, and the
two results below are the two halves of that trade in the form a transposition table needs. -/

omit [BoundedOrder α] in
private theorem max_window_continue {a b m b' m' w n : α}
    (hab : max m a < b) (hb : b ≤ b') (hm : m' ≤ m)
    (hf : Fishburn (max m a) b w n) (hnot : ¬b ≤ max m n) :
    ¬b' ≤ max m' w ∧ max m' w ≤ max m n := by
  unfold Fishburn at hf; constructor <;> order_grind

omit [BoundedOrder α] in
private theorem min_window_continue {a b m a' m' w n : α}
    (hab : a < min m b) (ha : a' ≤ a) (hm : m ≤ m')
    (hf : Fishburn a (min m b) w n) (hnot : ¬min m n ≤ a) :
    ¬min m' w ≤ a' ∧ min m n ≤ min m' w := by
  unfold Fishburn at hf; constructor <;> order_grind

mutual
/-- **Narrowing the window can only make a fail-soft result less precise (Lemma 27.6).** Let $t$
be a game tree over a bounded linear order and $p$ the player to move, and let $a < b$ with the
second window around the first, $a' \le a$ and $b \le b'$. Then the narrow-window result
`(alphaBetaSoft p a b t).ret` satisfies Fishburn's relation for the wide-window result
`(alphaBetaSoft p a' b' t).ret` and the narrow window $[a, b]$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5, Lemma 27.6)][nipkow2025functional]. -/
theorem alphaBetaSoft_fishburn_windows : ∀ (p : Bool) {a b a' b' : α} (t : GameTree α),
    a < b → a' ≤ a → b ≤ b' →
      Fishburn a b (alphaBetaSoft p a' b' t).ret (alphaBetaSoft p a b t).ret
  | _, _, _, _, _, .leaf x, _, _, _ => by simp [alphaBetaSoft, Fishburn]
  | true, a, b, a', b', .node ts, h, ha, hb => by
      simp only [alphaBetaSoft]
      have := alphaBetaSoftList_true_fishburn_windows (a := a) (b := b) (m := (⊥ : α))
        (a' := a') (b' := b') (m' := (⊥ : α)) ts (by simpa using h) ha hb le_rfl
      simpa using this
  | false, a, b, a', b', .node ts, h, ha, hb => by
      simp only [alphaBetaSoft]
      have := alphaBetaSoftList_false_fishburn_windows (a := a) (b := b) (m := (⊤ : α))
        (a' := a') (b' := b') (m' := (⊤ : α)) ts (by simpa using h) ha hb le_rfl
      simpa using this

/-- **Narrowing the maximizer's scan.** Let $ts$ be a list of game trees over a bounded linear
order, and let $\max(m, a) < b$, $a' \le a$, $b \le b'$ and $m' \le m$, so the second scan has both
the wider window and the less advanced accumulator. Then the first scan's result satisfies
Fishburn's relation for the second scan's result and the window $[\max(m, a), b]$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5, Lemma 27.6, list part)][nipkow2025functional]. -/
theorem alphaBetaSoftList_true_fishburn_windows {a b m a' b' m' : α} :
    ∀ (ts : List (GameTree α)), max m a < b → a' ≤ a → b ≤ b' → m' ≤ m →
      Fishburn (max m a) b (alphaBetaSoftList true a' b' m' ts).ret
        (alphaBetaSoftList true a b m ts).ret
  | [], h, ha, hb, hm => by
      simp only [alphaBetaSoftList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h, ha, hb, hm => by
      have ht := alphaBetaSoft_fishburn_windows false t h (a' := max m' a') (b' := b')
        (by order_grind) hb
      simp only [alphaBetaSoftList, TimeM.ret_bind]
      by_cases hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hstop]
        by_cases hw : b' ≤ max m' (alphaBetaSoft false (max m' a') b' t).ret
        · rw [ite_eq_left hw]; unfold Fishburn at *; order_grind
        · rw [ite_eq_right hw]
          have hge := le_alphaBetaSoftList_true a' b'
            (max m' (alphaBetaSoft false (max m' a') b' t).ret) ts
          unfold Fishburn at *; order_grind
      · obtain ⟨hnot, hle⟩ := max_window_continue h hb hm ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_true_fishburn_windows (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) (a' := a') (b' := b')
          (m' := max m' (alphaBetaSoft false (max m' a') b' t).ret) ts
          (by order_grind) ha hb hle
        have hge := le_alphaBetaSoftList_true a b
          (max m (alphaBetaSoft false (max m a) b t).ret) ts
        have hge' := le_alphaBetaSoftList_true a' b'
          (max m' (alphaBetaSoft false (max m' a') b' t).ret) ts
        unfold Fishburn at *; order_grind

/-- **Narrowing the minimizer's scan.** Let $ts$ be a list of game trees over a bounded linear
order, and let $a < \min(m, b)$, $a' \le a$, $b \le b'$ and $m \le m'$. Then the first scan's result
satisfies Fishburn's relation for the second scan's result and the window $[a, \min(m, b)]$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Linear.thy`,
`fishburn_ab_max'_windows`, minimizing list part)][nipkow2024alphabeta]. -/
theorem alphaBetaSoftList_false_fishburn_windows {a b m a' b' m' : α} :
    ∀ (ts : List (GameTree α)), a < min m b → a' ≤ a → b ≤ b' → m ≤ m' →
      Fishburn a (min m b) (alphaBetaSoftList false a' b' m' ts).ret
        (alphaBetaSoftList false a b m ts).ret
  | [], h, ha, hb, hm => by
      simp only [alphaBetaSoftList, TimeM.ret_pure]
      unfold Fishburn; order_grind
  | t :: ts, h, ha, hb, hm => by
      have ht := alphaBetaSoft_fishburn_windows true t h (a' := a') (b' := min m' b')
        ha (by order_grind)
      simp only [alphaBetaSoftList, TimeM.ret_bind]
      by_cases hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a
      · rw [ite_eq_left hstop]
        by_cases hw : min m' (alphaBetaSoft true a' (min m' b') t).ret ≤ a'
        · rw [ite_eq_left hw]; unfold Fishburn at *; order_grind
        · rw [ite_eq_right hw]
          have hle := alphaBetaSoftList_false_le a' b'
            (min m' (alphaBetaSoft true a' (min m' b') t).ret) ts
          unfold Fishburn at *; order_grind
      · obtain ⟨hnot, hle⟩ := min_window_continue h ha hm ht hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_false_fishburn_windows (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) (a' := a') (b' := b')
          (m' := min m' (alphaBetaSoft true a' (min m' b') t).ret) ts
          (by order_grind) ha hb hle
        have hle2 := alphaBetaSoftList_false_le a b
          (min m (alphaBetaSoft true a (min m b) t).ret) ts
        have hle3 := alphaBetaSoftList_false_le a' b'
          (min m' (alphaBetaSoft true a' (min m' b') t).ret) ts
        unfold Fishburn at *; order_grind
end

mutual
/-- **A narrower window evaluates no more leaves.** Let $t$ be a game tree over a bounded linear
order and $p$ the player to move, and let $a < b$ with $a' \le a$ and $b \le b'$. Then
`(alphaBetaSoft p a b t).time ≤ (alphaBetaSoft p a' b' t).time`: the search of the narrow window
evaluates at most as many leaves as the search of the wide one. Derived here. Theorem 27.5 of the
source says the narrow search traverses a prefix of the tree the wide one traverses, which a leaf
count doesn't capture, since empty inner nodes cost nothing. -/
theorem alphaBetaSoft_time_le_time_of_windows : ∀ (p : Bool) {a b a' b' : α} (t : GameTree α),
    a < b → a' ≤ a → b ≤ b' →
      (alphaBetaSoft p a b t).time ≤ (alphaBetaSoft p a' b' t).time
  | _, _, _, _, _, .leaf x, _, _, _ => by simp [alphaBetaSoft]
  | true, a, b, a', b', .node ts, h, ha, hb => by
      simp only [alphaBetaSoft]
      exact alphaBetaSoftList_true_time_le_time_of_windows (a := a) (b := b) (m := (⊥ : α))
        (a' := a') (b' := b') (m' := (⊥ : α)) ts (by simpa using h) ha hb le_rfl
  | false, a, b, a', b', .node ts, h, ha, hb => by
      simp only [alphaBetaSoft]
      exact alphaBetaSoftList_false_time_le_time_of_windows (a := a) (b := b) (m := (⊤ : α))
        (a' := a') (b' := b') (m' := (⊤ : α)) ts (by simpa using h) ha hb le_rfl

/-- **A narrower window for the maximizer's scan evaluates no more leaves.** Let $ts$ be a list of
game trees over a bounded linear order, and let $\max(m, a) < b$, $a' \le a$, $b \le b'$ and
$m' \le m$. Then the first scan evaluates at most as many leaves as the second. Derived here. -/
theorem alphaBetaSoftList_true_time_le_time_of_windows {a b m a' b' m' : α} :
    ∀ (ts : List (GameTree α)), max m a < b → a' ≤ a → b ≤ b' → m' ≤ m →
      (alphaBetaSoftList true a b m ts).time ≤ (alphaBetaSoftList true a' b' m' ts).time
  | [], _, _, _, _ => by simp [alphaBetaSoftList]
  | t :: ts, h, ha, hb, hm => by
      have hchild := alphaBetaSoft_time_le_time_of_windows false t h (a' := max m' a') (b' := b')
        (by order_grind) hb
      simp only [alphaBetaSoftList, TimeM.time_bind]
      by_cases hstop : b ≤ max m (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hstop]
        simp only [TimeM.time_pure]
        split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
      · have hf := alphaBetaSoft_fishburn_windows false t h (a' := max m' a') (b' := b')
          (by order_grind) hb
        obtain ⟨hnot, hle⟩ := max_window_continue h hb hm hf hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_true_time_le_time_of_windows (a := a) (b := b)
          (m := max m (alphaBetaSoft false (max m a) b t).ret) (a' := a') (b' := b')
          (m' := max m' (alphaBetaSoft false (max m' a') b' t).ret) ts
          (by order_grind) ha hb hle
        omega

/-- **A narrower window for the minimizer's scan evaluates no more leaves.** Let $ts$ be a list of
game trees over a bounded linear order, and let $a < \min(m, b)$, $a' \le a$, $b \le b'$ and
$m \le m'$. Then the first scan evaluates at most as many leaves as the second. Derived here. -/
theorem alphaBetaSoftList_false_time_le_time_of_windows {a b m a' b' m' : α} :
    ∀ (ts : List (GameTree α)), a < min m b → a' ≤ a → b ≤ b' → m ≤ m' →
      (alphaBetaSoftList false a b m ts).time ≤ (alphaBetaSoftList false a' b' m' ts).time
  | [], _, _, _, _ => by simp [alphaBetaSoftList]
  | t :: ts, h, ha, hb, hm => by
      have hchild := alphaBetaSoft_time_le_time_of_windows true t h (a' := a') (b' := min m' b')
        ha (by order_grind)
      simp only [alphaBetaSoftList, TimeM.time_bind]
      by_cases hstop : min m (alphaBetaSoft true a (min m b) t).ret ≤ a
      · rw [ite_eq_left hstop]
        simp only [TimeM.time_pure]
        split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega
      · have hf := alphaBetaSoft_fishburn_windows true t h (a' := a') (b' := min m' b')
          ha (by order_grind)
        obtain ⟨hnot, hle⟩ := min_window_continue h ha hm hf hstop
        rw [ite_eq_right hstop, ite_eq_right hnot]
        have hrec := alphaBetaSoftList_false_time_le_time_of_windows (a := a) (b := b)
          (m := min m (alphaBetaSoft true a (min m b) t).ret) (a' := a') (b' := b')
          (m' := min m' (alphaBetaSoft true a' (min m' b') t).ret) ts
          (by order_grind) ha hb hle
        omega
end

end Cslib.Algorithms.Lean.AlphaBeta
