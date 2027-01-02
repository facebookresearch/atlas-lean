/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.AlphaBeta
public import Mathlib.Order.SuccPred.Basic

/-!
# Principal variation search returns the minimax value

**Question.** Alpha-beta pruning searches every child of a position with the same window. When the
first child is likely the best, it is cheaper to only test the other children: does this child beat
the best value found so far? Principal variation search does this with a window that holds no
value strictly inside, and searches a child again with a real window only when the test says it
is better. Does it still return the minimax value?

**Setting.** As in `AlphaBeta`: finite game trees, values in a bounded linear order, one unit of
cost per evaluated leaf. The values must have immediate neighbours: every value other than the top
has a successor and every value other than the bottom a predecessor, as in a finite
chain.

* `pvs`, `pvsList`, `scoutList`: principal variation search. The first child of a position is
  searched with the window $[a, b]$; each later child is first searched with the null window
  $[a', \operatorname{succ} a']$ for the maximizer ($[\operatorname{pred} b', b']$ for the
  minimizer) around the best value so far, and searched again only when it beats that value.
* `pvs_spec`: for $a \le b$ the result agrees with the minimax value after clamping both to
  $[a, b]$, as for alpha-beta pruning (`alphaBeta_spec`).
* `pvs_bot_top`: with the full window the result is the minimax value.

**Reading.** The null window decides: clamping a value to $[a', \operatorname{succ} a']$ keeps only
whether it is at most $a'$ or at least $\operatorname{succ} a'$, and no value lies strictly
between them. The tests show a tree on which principal variation search evaluates fewer leaves
than alpha-beta pruning and a tree on which it evaluates more.

## References

* J. Pearl, *Asymptotic properties of minimax trees and game-searching procedures*, Artificial
  Intelligence 14 (1980), 113–138.
* T. A. Marsland and M. Campbell, *Parallel search of strongly ordered game trees*, ACM Computing
  Surveys 14 (1982), 533–551.
* A. Reinefeld, *An improvement of the Scout tree search algorithm*, ICCA Journal 6 (1983), 4–14.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean Order

universe u

variable {α : Type u} [LinearOrder α]

-- After the second search with the window `[s, b]` of a child whose value is at least `s`, the new
-- best value `max s w` has the clamped value of the child.
private theorem clamp_research_max {a s b w m : α} (hs : s ≤ b) (hm : s ≤ m)
    (h : max s (min b w) = max s (min b m)) : max a (min b (max s w)) = max a (min b m) := by
  rw [min_max_distrib_left, min_eq_right hs, h, max_eq_right (le_min hs hm)]

-- After the second search with the window `[a, s]` of a child whose value is at most `s`, the new
-- bound `min s w` has the clamped value of the child.
private theorem clamp_research_min {a s b w m : α} (hs : s ≤ b) (hm : m ≤ s)
    (h : max a (min s w) = max a (min s m)) : max a (min b (min s w)) = max a (min b m) := by
  rw [min_eq_right ((min_le_left s w).trans hs), h, min_eq_right hm, min_eq_right (hm.trans hs)]

section Succ

variable [SuccOrder α]

-- Clamped to the null window above a value other than the top, a value stays at the bottom of
-- the window exactly when it is at most that value.
private theorem clamp_succ_eq_iff {a : α} (ha : ¬IsMax a) (x : α) :
    max a (min (succ a) x) = a ↔ x ≤ a := by
  have hs := lt_succ_of_not_isMax ha
  constructor
  · intro h
    rcases min_le_iff.1 (max_eq_left_iff.1 h) with h' | h'
    · exact absurd h' (not_le.2 hs)
    · exact h'
  · intro h
    exact max_eq_left ((min_le_right _ _).trans h)

end Succ

section Pred

variable [PredOrder α]

-- Clamped to the null window below a value other than the bottom, a value reaches the top of the
-- window exactly when it is at least that value.
private theorem clamp_pred_eq_iff {b : α} (hb : ¬IsMin b) (x : α) :
    max (pred b) (min b x) = b ↔ b ≤ x := by
  have hp := pred_lt_of_not_isMin hb
  constructor
  · intro h
    rcases max_eq_iff.1 h with h' | h'
    · exact absurd h'.1 (ne_of_lt hp)
    · exact min_eq_left_iff.1 h'.1
  · intro h
    rw [min_eq_left h, max_eq_right hp.le]

end Pred

variable [SuccOrder α] [PredOrder α]

mutual

/-- **Principal variation search.** For a player $p$ to move and values $a$ and $b$ in a linear
order with immediate successors and predecessors, principal variation search with window $[a, b]$
returns the value of a leaf at a cost of one unit (one leaf evaluation), and on an inner node runs
the principal variation scan of its children for $p$ with window $[a, b]$.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance; written here for the game trees and the cost model of alpha-beta pruning. -/
def pvs : Bool → α → α → GameTree α → TimeM ℕ α
  | _, _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | p, a, b, .node ts => pvsList p a b ts

/-- **Principal variation scan of the children.** Given the player $p$ to move, values $a$ and $b$
and a list of game trees, the scan searches the first child for the other player with the window
$[a, b]$, exactly as the alpha-beta scan does: the maximizer replaces $a$ by $\max(a, v)$ and the
minimizer replaces $b$ by $\min(b, v)$, where $v$ is the value returned, and the scan stops as
soon as $b \le a$. Otherwise the other children go to the null-window scan with the new
bounds. An empty list returns $a$ for the maximizer and $b$ for the minimizer. The cost is the
total cost of the searches made.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance. -/
def pvsList : Bool → α → α → List (GameTree α) → TimeM ℕ α
  | true, a, _, [] => pure a
  | false, _, b, [] => pure b
  | true, a, b, t :: ts => do
      let v ← pvs false a b t
      let a' := max a v
      if b ≤ a' then pure a' else scoutList true a' b ts
  | false, a, b, t :: ts => do
      let v ← pvs true a b t
      let b' := min b v
      if b' ≤ a then pure b' else scoutList false a b' ts

/-- **Null-window scan of the later children.** For the maximizer with best value $a$ and upper
bound $b$, each child is first searched for the minimizer with the null window
$[a, \operatorname{succ} a]$. If the value returned is at most $a$, the child is skipped. If not,
the child beats $a$: when $\operatorname{succ} a = b$ the scan stops and returns the larger of $a$
and that value; otherwise the child is searched again with the window $[\operatorname{succ} a, b]$,
the best value becomes the larger of $\operatorname{succ} a$ and the value $w$ returned, and the
scan stops if it reaches $b$. The minimizer is symmetric, with the null window
$[\operatorname{pred} b, b]$, the second search with the window $[a, \operatorname{pred} b]$ and
the new bound the smaller of $\operatorname{pred} b$ and $w$. An empty list returns $a$ for the
maximizer and $b$ for the minimizer. Both searches of a child count towards the cost.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance. -/
def scoutList : Bool → α → α → List (GameTree α) → TimeM ℕ α
  | true, a, _, [] => pure a
  | false, _, b, [] => pure b
  | true, a, b, t :: ts => do
      let v ← pvs false a (succ a) t
      if v ≤ a then scoutList true a b ts
      else if b ≤ succ a then pure (max a v)
      else do
        let w ← pvs false (succ a) b t
        let a' := max (succ a) w
        if b ≤ a' then pure a' else scoutList true a' b ts
  | false, a, b, t :: ts => do
      let v ← pvs true (pred b) b t
      if b ≤ v then scoutList false a b ts
      else if pred b ≤ a then pure (min b v)
      else do
        let w ← pvs true a (pred b) t
        let b' := min (pred b) w
        if b' ≤ a then pure b' else scoutList false a b' ts

end

-- The maximizer's null-window scan returns at least its best value.
private theorem le_scoutList_true (b : α) :
    ∀ (ts : List (GameTree α)) (a : α), a ≤ (scoutList true a b ts).ret
  | [], a => le_refl a
  | t :: ts, a => by
      simp only [scoutList, TimeM.ret_bind]
      split_ifs with h1 h2
      · exact le_scoutList_true b ts a
      · exact le_max_left _ _
      · simp only [TimeM.ret_bind]
        split_ifs
        · exact (le_succ a).trans (le_max_left _ _)
        · exact ((le_succ a).trans (le_max_left _ _)).trans (le_scoutList_true b ts _)

-- The minimizer's null-window scan returns at most its upper bound.
private theorem scoutList_false_le (a : α) :
    ∀ (ts : List (GameTree α)) (b : α), (scoutList false a b ts).ret ≤ b
  | [], b => le_refl b
  | t :: ts, b => by
      simp only [scoutList, TimeM.ret_bind]
      split_ifs with h1 h2
      · exact scoutList_false_le a ts b
      · exact min_le_left _ _
      · simp only [TimeM.ret_bind]
        split_ifs
        · exact (min_le_left _ _).trans (pred_le b)
        · exact (scoutList_false_le a ts _).trans ((min_le_left _ _).trans (pred_le b))

variable [BoundedOrder α]

mutual

/-- **Principal variation search is correct, for values in a bounded linear order in which every
element other than the top has an immediate successor and every element other than the bottom an
immediate predecessor, and a window [a, b] with a ≤ b.** Let $t$ be a game tree with values in
such an order, $p$ the player to move and $a \le b$. Then the value returned by principal variation
search on $t$ for $p$ with the window $[a, b]$ agrees with the minimax value of $t$ for $p$ after
clamping both to $[a, b]$: $\max(a, \min(b, r)) = \max(a, \min(b, v))$, where $r$ is the value
returned and $v$ the minimax value, the guarantee of alpha-beta pruning.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance; the proof is derived here. -/
theorem pvs_spec : ∀ (p : Bool) (a b : α) (t : GameTree α), a ≤ b →
    max a (min b (pvs p a b t).ret) = max a (min b (minimax p t))
  | _, _, _, .leaf x, _ => by simp [pvs, minimax]
  | p, a, b, .node ts, h => by
      simp only [pvs, minimax]
      exact pvsList_spec p a b ts h

/-- **The principal variation scan is correct, for values in a bounded linear order in which every
element other than the top has an immediate successor and every element other than the bottom an
immediate predecessor, and a window [a, b] with a ≤ b.** Let $p$ be the player to move, $ts$ a
list of game trees with values in such an order and $a \le b$. Let $r$ be the value returned by the
principal variation scan of $ts$ for $p$ with the window $[a, b]$ and $m$ the best value for $p$
among $ts$: the maximum of their minimax values for the minimizer ($\bot$ if $ts$ is empty) when
$p$ is the maximizer, the minimum of their minimax values for the maximizer ($\top$ if $ts$ is
empty) when $p$ is the minimizer. Then $\max(a, \min(b, r)) = \max(a, \min(b, m))$.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance; the proof is derived here. -/
theorem pvsList_spec : ∀ (p : Bool) (a b : α) (ts : List (GameTree α)), a ≤ b →
    max a (min b (pvsList p a b ts).ret) = max a (min b (minimaxList p ts))
  | true, a, b, [], h => by simp [pvsList, minimaxList, h]
  | false, a, b, [], h => by simp [pvsList, minimaxList, h]
  | true, a, b, t :: ts, h => by
      have ih := pvs_spec false a b t h
      simp only [pvsList, minimaxList, TimeM.ret_bind]
      split_ifs with hc
      · exact max_cut a b _ _ _ h ih hc
      · have hlt : max a (pvs false a b t).ret < b := not_le.1 hc
        exact max_rec a b _ _ _ _ h ih (le_scoutList_true b ts _)
          (scoutList_spec true _ b ts hlt)
  | false, a, b, t :: ts, h => by
      have ih := pvs_spec true a b t h
      simp only [pvsList, minimaxList, TimeM.ret_bind]
      split_ifs with hc
      · exact min_cut a b _ _ _ h ih hc
      · have hlt : a < min b (pvs true a b t).ret := not_le.1 hc
        exact min_rec a b _ _ _ _ ih hlt (scoutList_false_le a ts _)
          (scoutList_spec false a _ ts hlt)

/-- **The null-window scan is correct, for values in a bounded linear order in which every element
other than the top has an immediate successor and every element other than the bottom an immediate
predecessor, and bounds a < b.** Let $p$ be the player to move, $ts$ a list of game trees with
values in such an order and $a < b$. Let $r$ be the value returned by the null-window scan of $ts$
for $p$ with the bounds $a$ and $b$ and $m$ the best value for $p$ among $ts$, as for the principal
variation scan. Then $\max(a, \min(b, r)) = \max(a, \min(b, m))$.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance; the proof is derived here. -/
theorem scoutList_spec : ∀ (p : Bool) (a b : α) (ts : List (GameTree α)), a < b →
    max a (min b (scoutList p a b ts).ret) = max a (min b (minimaxList p ts))
  | true, a, b, [], h => by simp [scoutList, minimaxList, h.le]
  | false, a, b, [], h => by simp [scoutList, minimaxList, h.le]
  | true, a, b, t :: ts, h => by
      have ha : ¬IsMax a := not_isMax_of_lt h
      have hs : a < succ a := lt_succ_of_not_isMax ha
      have hsb : succ a ≤ b := succ_le_of_lt h
      have ihn := pvs_spec false a (succ a) t hs.le
      have ihr := pvs_spec false (succ a) b t hsb
      simp only [scoutList, minimaxList, TimeM.ret_bind]
      split_ifs with h1 h2
      · -- the null window fails low: the child is at most `a`
        have hm : minimax false t ≤ a :=
          (clamp_succ_eq_iff ha _).1 (ihn.symm.trans ((clamp_succ_eq_iff ha _).2 h1))
        refine max_rec a b a _ _ _ h.le ?_ (by simpa using le_scoutList_true b ts a)
          (by simpa using scoutList_spec true a b ts h)
        rw [min_eq_right h.le, max_eq_left ((min_le_right _ _).trans hm), max_self]
      · -- the null window fails high at the top of the window: cut
        have hm : succ a ≤ minimax false t := succ_le_of_lt (not_le.1 fun h' =>
          h1 ((clamp_succ_eq_iff ha _).1 (ihn.trans ((clamp_succ_eq_iff ha _).2 h'))))
        have hv : succ a ≤ (pvs false a (succ a) t).ret := succ_le_of_lt (not_le.1 h1)
        refine max_cut a b _ _ _ h.le ?_ ((h2.trans hv).trans (le_max_right _ _))
        rw [min_eq_left (h2.trans hv), min_eq_left (h2.trans hm)]
      · -- the null window fails high below `b`: search again with the window `[succ a, b]`
        have hm : succ a ≤ minimax false t := succ_le_of_lt (not_le.1 fun h' =>
          h1 ((clamp_succ_eq_iff ha _).1 (ihn.trans ((clamp_succ_eq_iff ha _).2 h'))))
        have hc := clamp_research_max (a := a) hsb hm ihr
        have hle : a ≤ max (succ a) (pvs false (succ a) b t).ret := hs.le.trans (le_max_left _ _)
        simp only [TimeM.ret_bind]
        split_ifs with h3
        · -- the new best value reaches `b`: cut
          have := max_cut a b _ _ (minimaxList true ts) h.le hc (h3.trans (le_max_right _ _))
          rwa [max_eq_right hle] at this
        · -- the new best value stays below `b`: go on
          refine max_rec a b _ _ _ _ h.le hc ?_ ?_
          · rw [max_eq_right hle]; exact le_scoutList_true b ts _
          · rw [max_eq_right hle]; exact scoutList_spec true _ b ts (not_le.1 h3)
  | false, a, b, t :: ts, h => by
      have hb : ¬IsMin b := not_isMin_of_lt h
      have hp : pred b < b := pred_lt_of_not_isMin hb
      have hap : a ≤ pred b := le_pred_of_lt h
      have ihn := pvs_spec true (pred b) b t hp.le
      have ihr := pvs_spec true a (pred b) t hap
      simp only [scoutList, minimaxList, TimeM.ret_bind]
      split_ifs with h1 h2
      · -- the null window fails high: the child is at least `b`
        have hm : b ≤ minimax true t :=
          (clamp_pred_eq_iff hb _).1 (ihn.symm.trans ((clamp_pred_eq_iff hb _).2 h1))
        refine min_rec a b b _ _ _ ?_ (by rwa [min_self]) (by simpa using scoutList_false_le a ts b)
          (by simpa using scoutList_spec false a b ts h)
        rw [min_eq_left hm, min_self]
      · -- the null window fails low at the bottom of the window: cut
        have hm : minimax true t ≤ pred b := le_pred_of_lt (not_le.1 fun h' =>
          h1 ((clamp_pred_eq_iff hb _).1 (ihn.trans ((clamp_pred_eq_iff hb _).2 h'))))
        have hv : (pvs true (pred b) b t).ret ≤ pred b := le_pred_of_lt (not_le.1 h1)
        refine min_cut a b _ _ _ h.le ?_ ((min_le_right _ _).trans (hv.trans h2))
        rw [max_eq_left ((min_le_right _ _).trans (hv.trans h2)),
          max_eq_left ((min_le_right _ _).trans (hm.trans h2))]
      · -- the null window fails low above `a`: search again with the window `[a, pred b]`
        have hm : minimax true t ≤ pred b := le_pred_of_lt (not_le.1 fun h' =>
          h1 ((clamp_pred_eq_iff hb _).1 (ihn.trans ((clamp_pred_eq_iff hb _).2 h'))))
        have hc := clamp_research_min hp.le hm ihr
        have hle : min (pred b) (pvs true a (pred b) t).ret ≤ b :=
          (min_le_left _ _).trans hp.le
        simp only [TimeM.ret_bind]
        split_ifs with h3
        · -- the new bound reaches `a`: cut
          have := min_cut a b _ _ (minimaxList false ts) h.le hc
            ((min_eq_right hle).trans_le h3)
          rwa [min_eq_right hle] at this
        · -- the new bound stays above `a`: go on
          refine min_rec a b _ _ _ _ hc ?_ ?_ ?_
          · rw [min_eq_right hle]; exact not_le.1 h3
          · rw [min_eq_right hle]; exact scoutList_false_le a ts _
          · rw [min_eq_right hle]; exact scoutList_spec false a _ ts (not_le.1 h3)

end

/-- **With the full window, principal variation search returns the minimax value, for values in a
bounded linear order in which every element other than the top has an immediate successor and
every element other than the bottom an immediate predecessor.** Let $t$ be a game tree with values
in such an order, with least element $\bot$ and greatest element $\top$. For either player $p$ to
move, principal variation search on $t$ for $p$ with the window $[\bot, \top]$ returns exactly the
minimax value of $t$ for $p$.

Source: J. Pearl (1980), T. A. Marsland and M. Campbell (1982) and A. Reinefeld (1983), in
substance; the proof is derived here. -/
theorem pvs_bot_top (p : Bool) (t : GameTree α) : (pvs p ⊥ ⊤ t).ret = minimax p t := by
  simpa using pvs_spec p ⊥ ⊤ t bot_le

end Cslib.Algorithms.Lean.AlphaBeta
