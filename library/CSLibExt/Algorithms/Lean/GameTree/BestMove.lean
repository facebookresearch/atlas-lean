/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import Mathlib.Order.Fin.Basic

import CSLibExt.Algorithms.Lean.GameTree.KnuthMoore

/-!
# Best moves from fail-soft alpha-beta pruning, and strategies that attain minimax

Fail-soft alpha-beta pruning returns a value, and a caller who wants to move still needs to know
which child that value came from. Searching every child again with a full window would answer the
question by giving up the pruning, so `alphaBetaSoftBestMoveList` carries an index through the
search itself. Each child gets the window left by the children before it, a child is kept only when
its reported score strictly beats the bound in hand, and the scan stops at the same cutoff
`alphaBetaSoftList` stops at. Nipkow's §27.1 asks which successor the player to move should
choose and then evaluates the tree instead, while §27.2.4 gives the fail-soft search; neither
section extracts the move or a strategy. The results in this file are derived here from
`CSLibExt.Algorithms.Lean.GameTree.FailSoft`; the same `GameTree`, `Bool` player (`true` for the
maximizer), bounded linear order, and `TimeM` cost of one unit per leaf evaluated run throughout.

Fishburn's relation is what makes a remembered index trustworthy even though pruned children
report bounds rather than exact values. A reported score lies on the same side of each end of the
window as the exact value does, so a child that didn't beat the incumbent couldn't really have
been better, and a child that beat it while falling short of a cutoff was searched exactly after
all. In a general window the cutoff case stays honest, and this is the part worth reading closely:

* `BestMoveMaxSpec` and `BestMoveMinSpec` say that earlier children are strictly worse than the
  score kept, that the kept child is good enough for the window, and nothing at all about the
  children after a cutoff. `alphaBetaSoftBestMoveListExamined` locates that suffix exactly, and
  the tests exhibit a cutoff whose unexamined suffix really does contain a better move.
* `alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList` and its dual say the scan evaluates
  exactly as many leaves as the corresponding fail-soft list search, accumulator included, while
  the score theorems say a kept score is that search's result. When nothing beats the bound, the
  scan says `none` even though the fail-soft accumulator may hold a sharper bound; there was no
  improving move to remember.
* `bestMoveList_spec` is the full-window payoff, for both players. A cutoff there can only happen
  at `⊤` or `⊥`, where a bound is already the value, so one fail-soft search returns the first
  optimal move and its exact minimax value, with ties going to the earliest child even when every
  child sits at the boundary.

From there the file makes the search play the game. Strategies see the history as well as the
subtree, so the guarantees hold against opponents that remember how play arrived where it is.
`optimalStrategy` plays the extracted best move at every node,
`minimax_le_play_optimalStrategy_true` and its dual say each side can enforce its half of the
minimax value, and `principalVariation` is the definite line both optimal strategies play,
reaching a leaf worth exactly that value. Trees with
empty inner nodes are excluded from completed play through `GameTree.NoEmptyNodes`, honestly,
because such a node has a conventional value but no leaf to reach. Threshold determinacy and
`zermelo` follow without another induction: in a finite win, loss, and draw tree, either player to
move, the minimax value decides which of the three situations holds, and the drawn case gives each
side a strategy ensuring a draw or better while neither can force a win.

## Cost

The cost model is the one `AlphaBeta.lean` sets: one unit per leaf evaluated, with comparisons and
bookkeeping free. Remembering the move therefore costs nothing in this model, and the time
equalities make that precise rather than plausible. The one boundary is the degenerate order with
`⊥ = ⊤` at the top level, where, for a nonempty list, the fail-soft accumulator starts at its
cutoff and stops after the first child while the best-move scan, whose bound nothing can beat,
searches them all;
`bestMoveList_time_eq_alphaBetaSoft` carries the hypothesis it needs. Building a strategy or a
principal variation isn't charged as a search at all, since `optimalStrategy` consults `bestMove`
at each node it reaches and a single `TimeM` number for a whole game would have to say which
opponent moves were being paid for.

## Relation to `MathlibExt.GameTheory`, and what's left for later

`MathlibExt.GameTheory` doesn't give a bridge this file can use, and forcing one would lose the
generality that matters here. Its `PerfectInfoGame` carries a real payoff for every player, names
the mover at each node, requires `n + 1` children, and represents play by dependent profiles; its
Zermelo theorem covers win-lose trees without draws. This file's trees take values in any bounded
linear order, alternate by a `Bool`, allow empty nodes, and charge for leaves. A general bounded
linear order needn't embed in the reals, the reals aren't bounded, and a payoff vector isn't a
single zero-sum value, so a bridge would need restricted values, the nonempty invariant, and a
translation between profiles and history-dependent strategies before it could say anything. That's
worth doing only if a caller needs subgame perfection or a normal form for these trees, and it
belongs in its own file.

Two other pieces are deliberately later. The chapter's figures, checked as concrete trees, don't
change any statement here, and building a tree from positions by a depth limit and a heuristic
evaluation is a construction with its own API. The second point deserves a warning in the meantime:
every optimality statement in this file is about the tree it's given. If those leaves carry
heuristic scores rather than terminal values, the best move and the principal variation are optimal
for that approximation, not for the underlying game.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.1 and §27.2.4)][nipkow2025functional]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

/-- Linear-order case analysis, in the role it plays in `FailSoft.lean`: a few boundary facts
here are pure order reasoning once the cutoff case is in context. -/
local macro "order_grind" : tactic =>
  `(tactic| grind [lt_of_le_of_ne, le_antisymm, lt_trichotomy])

variable {α : Type u} [LinearOrder α] [BoundedOrder α]

/-! ## The best-move scan in a general window -/

/-- **Fail-soft alpha-beta scan that remembers the move.** Given the player $p$ to move (`true` for
the maximizer), a window $[a, b]$ over a bounded linear order, and a list of children, the maximizer
runs `alphaBetaSoft` for the minimizer on the children in order. The first child gets the window
$[a, b]$, and every later child gets the window whose lower end is the best score in hand, exactly
the bound the earlier children established. The scan keeps a child only when its reported score
strictly beats that bound, stops as soon as a kept score reaches $b$, and returns the kept child's
zero-based index with the score that child reported; it returns `none` when no child beat $a$. The
minimizer is the dual, lowering the upper end and stopping at $a$. The cost is the total cost of the
child searches, one unit per leaf evaluated, so keeping the index is free. A score returned at a
cutoff need not be the kept child's exact minimax value, and that child need not be the best in the
whole list; `BestMoveMaxSpec` and `BestMoveMinSpec` say precisely what does hold. -/
def alphaBetaSoftBestMoveList : Bool → α → α → List (GameTree α) →
    TimeM ℕ (Option (ℕ × α))
  | _, _, _, [] => pure none
  | true, a, b, t :: ts => do
      let r ← alphaBetaSoft false a b t
      if a < r then
        if b ≤ r then pure (some (0, r))
        else do
          let rest ← alphaBetaSoftBestMoveList true r b ts
          pure (match rest with
            | none => some (0, r)
            | some p => some (p.1 + 1, p.2))
      else do
        let rest ← alphaBetaSoftBestMoveList true a b ts
        pure (match rest with
          | none => none
          | some p => some (p.1 + 1, p.2))
  | false, a, b, t :: ts => do
      let r ← alphaBetaSoft true a b t
      if r < b then
        if r ≤ a then pure (some (0, r))
        else do
          let rest ← alphaBetaSoftBestMoveList false a r ts
          pure (match rest with
            | none => some (0, r)
            | some p => some (p.1 + 1, p.2))
      else do
        let rest ← alphaBetaSoftBestMoveList false a b ts
        pure (match rest with
          | none => none
          | some p => some (p.1 + 1, p.2))

private theorem alphaBetaSoftBestMoveList_true_cons_ret (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList true a b (t :: ts)).ret =
      if a < (alphaBetaSoft false a b t).ret then
        if b ≤ (alphaBetaSoft false a b t).ret then some (0, (alphaBetaSoft false a b t).ret)
        else
          match (alphaBetaSoftBestMoveList true (alphaBetaSoft false a b t).ret b ts).ret with
          | none => some (0, (alphaBetaSoft false a b t).ret)
          | some p => some (p.1 + 1, p.2)
      else
        match (alphaBetaSoftBestMoveList true a b ts).ret with
        | none => none
        | some p => some (p.1 + 1, p.2) := by
  simp only [alphaBetaSoftBestMoveList, TimeM.ret_bind]
  split_ifs <;> simp

private theorem alphaBetaSoftBestMoveList_false_cons_ret (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList false a b (t :: ts)).ret =
      if (alphaBetaSoft true a b t).ret < b then
        if (alphaBetaSoft true a b t).ret ≤ a then some (0, (alphaBetaSoft true a b t).ret)
        else
          match (alphaBetaSoftBestMoveList false a (alphaBetaSoft true a b t).ret ts).ret with
          | none => some (0, (alphaBetaSoft true a b t).ret)
          | some p => some (p.1 + 1, p.2)
      else
        match (alphaBetaSoftBestMoveList false a b ts).ret with
        | none => none
        | some p => some (p.1 + 1, p.2) := by
  simp only [alphaBetaSoftBestMoveList, TimeM.ret_bind]
  split_ifs <;> simp

/-- **What the maximizer's best-move scan returns.** For a window $[a, b]$, a list `ts` of children
over a bounded linear order, and an optional index and score,
`BestMoveMaxSpec a b ts` says the following. A `none` result means every child's minimax value, with
the minimizer to move, is at most $a$. A result `some (i, m)` means $a < m$, the child at index $i$
exists and is worth at least $m$, and every earlier child is worth strictly less than $m$, which is
the tie rule: the scan changes its mind only on a strict improvement. When $m < b$ there was no
cutoff, so $m$ is the kept child's exact value and no child in the list is worth more. When $b \le
m$ the specification deliberately says nothing about the children after the cutoff, because the scan
never looked at them and one of them may be better. -/
def BestMoveMaxSpec (a b : α) (ts : List (GameTree α)) : Option (ℕ × α) → Prop
  | none => ∀ t ∈ ts, minimax false t ≤ a
  | some (i, m) =>
      a < m ∧ ∃ t, ts[i]? = some t ∧ m ≤ minimax false t ∧
        (∀ j u, j < i → ts[j]? = some u → minimax false u < m) ∧
        (m < b → m = minimax false t ∧ ∀ u ∈ ts, minimax false u ≤ m)

/-- **What the minimizer's best-move scan returns.** For a window $[a, b]$, a list `ts` of children
over a bounded linear order, and an optional index and score,
`BestMoveMinSpec a b ts` is the dual of `BestMoveMaxSpec`. A `none` result means every child's
minimax value, with the maximizer to move, is at least $b$. A result `some (i, m)` means $m < b$,
the child at index $i$ is worth at most $m$, and every earlier child is worth strictly more than
$m$. When $a < m$ there was no cutoff, so $m$ is exact and no child is worth less; when $m \le a$
the children after the cutoff are left undescribed, as they should be. -/
def BestMoveMinSpec (a b : α) (ts : List (GameTree α)) : Option (ℕ × α) → Prop
  | none => ∀ t ∈ ts, b ≤ minimax true t
  | some (i, m) =>
      m < b ∧ ∃ t, ts[i]? = some t ∧ minimax true t ≤ m ∧
        (∀ j u, j < i → ts[j]? = some u → m < minimax true u) ∧
        (a < m → m = minimax true t ∧ ∀ u ∈ ts, m ≤ minimax true u)

/-- **The maximizer's fail-soft best-move scan is correct in every nonempty window.** Let `ts` be a
list of children over a bounded linear order and let $a < b$. Then `BestMoveMaxSpec a b ts` holds
for the result of `alphaBetaSoftBestMoveList true a b ts`. Fishburn's relation for each child search
is what makes this work: a reported score lies on the same side of each end of the window as the
exact value, so a child that didn't beat the bound in hand couldn't really have been better,
while a child that beat it and fell short of the cutoff was searched exactly. Derived here from
`alphaBetaSoft_fishburn`. -/
theorem alphaBetaSoftBestMoveList_true_spec {b : α} (ts : List (GameTree α)) {a : α}
    (hab : a < b) :
    BestMoveMaxSpec a b ts (alphaBetaSoftBestMoveList true a b ts).ret := by
  induction ts generalizing a with
  | nil => simp [alphaBetaSoftBestMoveList, BestMoveMaxSpec]
  | cons t ts ih =>
      have ht := alphaBetaSoft_fishburn false t hab
      rw [alphaBetaSoftBestMoveList_true_cons_ret]
      by_cases hbeat : a < (alphaBetaSoft false a b t).ret
      · rw [ite_eq_left hbeat]
        by_cases hcut : b ≤ (alphaBetaSoft false a b t).ret
        · rw [ite_eq_left hcut]
          refine ⟨hbeat, t, by simp, ht.le_value hbeat, ?_, ?_⟩
          · intro j u hj; omega
          · intro hmb; exact absurd (hmb.trans_le hcut) (lt_irrefl _)
        · rw [ite_eq_right hcut]
          have hrb : (alphaBetaSoft false a b t).ret < b := lt_of_not_ge hcut
          have hexact : (alphaBetaSoft false a b t).ret = minimax false t :=
            ht.2.1 ⟨hbeat, hrb⟩
          have hih := ih hrb
          cases hrec :
              (alphaBetaSoftBestMoveList true (alphaBetaSoft false a b t).ret b ts).ret with
          | none =>
              rw [hrec] at hih
              refine ⟨hbeat, t, by simp, le_of_eq hexact, ?_, ?_⟩
              · intro j u hj; omega
              · intro _
                refine ⟨hexact, ?_⟩
                intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact le_of_eq hexact.symm
                · exact hih u hu
          | some p =>
              obtain ⟨i, m⟩ := p
              rw [hrec] at hih
              obtain ⟨hrm, u, hu, hmu, hbefore, hexhaust⟩ := hih
              refine ⟨hbeat.trans hrm, u, by simp [hu], hmu, ?_, ?_⟩
              · intro j v hj hjv
                cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hjv
                    subst hjv
                    rw [← hexact]; exact hrm
                | succ j =>
                    simp only [List.getElem?_cons_succ] at hjv
                    exact hbefore j v (by omega) hjv
              · intro hmb
                obtain ⟨hmexact, hall⟩ := hexhaust hmb
                refine ⟨hmexact, ?_⟩
                intro v hv
                simp only [List.mem_cons] at hv
                rcases hv with rfl | hv
                · exact le_of_lt (hexact ▸ hrm)
                · exact hall v hv
      · rw [ite_eq_right hbeat]
        have hle : minimax false t ≤ a :=
          (ht.1 (le_of_not_gt hbeat)).trans (le_of_not_gt hbeat)
        have hih := ih hab
        cases hrec : (alphaBetaSoftBestMoveList true a b ts).ret with
        | none =>
            rw [hrec] at hih
            intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact hle
            · exact hih u hu
        | some p =>
            obtain ⟨i, m⟩ := p
            rw [hrec] at hih
            obtain ⟨ham, u, hu, hmu, hbefore, hexhaust⟩ := hih
            refine ⟨ham, u, by simp [hu], hmu, ?_, ?_⟩
            · intro j v hj hjv
              cases j with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hjv
                  subst hjv
                  exact hle.trans_lt ham
              | succ j =>
                  simp only [List.getElem?_cons_succ] at hjv
                  exact hbefore j v (by omega) hjv
            · intro hmb
              obtain ⟨hmexact, hall⟩ := hexhaust hmb
              refine ⟨hmexact, ?_⟩
              intro v hv
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact hle.trans ham.le
              · exact hall v hv

/-- **The minimizer's fail-soft best-move scan is correct in every nonempty window.** Let `ts` be a
list of children over a bounded linear order and let $a < b$. Then `BestMoveMinSpec a b ts` holds
for the result of `alphaBetaSoftBestMoveList false a b ts`, by the dual Fishburn argument. Derived
here from `alphaBetaSoft_fishburn`. -/
theorem alphaBetaSoftBestMoveList_false_spec {a : α} (ts : List (GameTree α)) {b : α}
    (hab : a < b) :
    BestMoveMinSpec a b ts (alphaBetaSoftBestMoveList false a b ts).ret := by
  induction ts generalizing b with
  | nil => simp [alphaBetaSoftBestMoveList, BestMoveMinSpec]
  | cons t ts ih =>
      have ht := alphaBetaSoft_fishburn true t hab
      rw [alphaBetaSoftBestMoveList_false_cons_ret]
      by_cases hbeat : (alphaBetaSoft true a b t).ret < b
      · rw [ite_eq_left hbeat]
        by_cases hcut : (alphaBetaSoft true a b t).ret ≤ a
        · rw [ite_eq_left hcut]
          refine ⟨hbeat, t, by simp, ht.1 hcut, ?_, ?_⟩
          · intro j u hj; omega
          · intro ham; exact absurd (hcut.trans_lt ham) (lt_irrefl _)
        · rw [ite_eq_right hcut]
          have har : a < (alphaBetaSoft true a b t).ret := lt_of_not_ge hcut
          have hexact : (alphaBetaSoft true a b t).ret = minimax true t :=
            ht.2.1 ⟨har, hbeat⟩
          have hih := ih har
          cases hrec :
              (alphaBetaSoftBestMoveList false a (alphaBetaSoft true a b t).ret ts).ret with
          | none =>
              rw [hrec] at hih
              refine ⟨hbeat, t, by simp, le_of_eq hexact.symm, ?_, ?_⟩
              · intro j u hj; omega
              · intro _
                refine ⟨hexact, ?_⟩
                intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact le_of_eq hexact
                · exact hih u hu
          | some p =>
              obtain ⟨i, m⟩ := p
              rw [hrec] at hih
              obtain ⟨hmr, u, hu, hmu, hbefore, hexhaust⟩ := hih
              refine ⟨hmr.trans hbeat, u, by simp [hu], hmu, ?_, ?_⟩
              · intro j v hj hjv
                cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hjv
                    subst hjv
                    rw [← hexact]; exact hmr
                | succ j =>
                    simp only [List.getElem?_cons_succ] at hjv
                    exact hbefore j v (by omega) hjv
              · intro ham
                obtain ⟨hmexact, hall⟩ := hexhaust ham
                refine ⟨hmexact, ?_⟩
                intro v hv
                simp only [List.mem_cons] at hv
                rcases hv with rfl | hv
                · exact le_of_lt (hexact ▸ hmr)
                · exact hall v hv
      · rw [ite_eq_right hbeat]
        have hle : b ≤ minimax true t := by
          have hb : b ≤ (alphaBetaSoft true a b t).ret := le_of_not_gt hbeat
          exact hb.trans (ht.2.2 hb)
        have hih := ih hab
        cases hrec : (alphaBetaSoftBestMoveList false a b ts).ret with
        | none =>
            rw [hrec] at hih
            intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact hle
            · exact hih u hu
        | some p =>
            obtain ⟨i, m⟩ := p
            rw [hrec] at hih
            obtain ⟨hmb, u, hu, hmu, hbefore, hexhaust⟩ := hih
            refine ⟨hmb, u, by simp [hu], hmu, ?_, ?_⟩
            · intro j v hj hjv
              cases j with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hjv
                  subst hjv
                  exact hmb.trans_le hle
              | succ j =>
                  simp only [List.getElem?_cons_succ] at hjv
                  exact hbefore j v (by omega) hjv
            · intro ham
              obtain ⟨hmexact, hall⟩ := hexhaust ham
              refine ⟨hmexact, ?_⟩
              intro v hv
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact hmb.le.trans hle
              · exact hall v hv

/-! ### What the scan didn't examine -/

/-- **How many children the best-move scan examines.** For a player $p$, a window $[a, b]$, and a
list of children, this counts the children `alphaBetaSoftBestMoveList p a b` searches at this node
before it returns, making the same branch decisions from the same reported scores. It counts
children, not leaves: the leaves are in the scan's `TimeM` cost. The point of the count is to locate
the unexamined suffix exactly, rather than leaving "the children after the cutoff" as a manner of
speaking. -/
def alphaBetaSoftBestMoveListExamined : Bool → α → α → List (GameTree α) → ℕ
  | _, _, _, [] => 0
  | true, a, b, t :: ts =>
      let r := (alphaBetaSoft false a b t).ret
      if a < r then
        if b ≤ r then 1 else alphaBetaSoftBestMoveListExamined true r b ts + 1
      else alphaBetaSoftBestMoveListExamined true a b ts + 1
  | false, a, b, t :: ts =>
      let r := (alphaBetaSoft true a b t).ret
      if r < b then
        if r ≤ a then 1 else alphaBetaSoftBestMoveListExamined false a r ts + 1
      else alphaBetaSoftBestMoveListExamined false a b ts + 1

private theorem alphaBetaSoftBestMoveListExamined_true_cons (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    alphaBetaSoftBestMoveListExamined true a b (t :: ts) =
      if a < (alphaBetaSoft false a b t).ret then
        if b ≤ (alphaBetaSoft false a b t).ret then 1
        else alphaBetaSoftBestMoveListExamined true (alphaBetaSoft false a b t).ret b ts + 1
      else alphaBetaSoftBestMoveListExamined true a b ts + 1 := by
  simp [alphaBetaSoftBestMoveListExamined]

private theorem alphaBetaSoftBestMoveListExamined_false_cons (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    alphaBetaSoftBestMoveListExamined false a b (t :: ts) =
      if (alphaBetaSoft true a b t).ret < b then
        if (alphaBetaSoft true a b t).ret ≤ a then 1
        else alphaBetaSoftBestMoveListExamined false a (alphaBetaSoft true a b t).ret ts + 1
      else alphaBetaSoftBestMoveListExamined false a b ts + 1 := by
  simp [alphaBetaSoftBestMoveListExamined]

/-- **The best-move scan examines at most the children it's given.** For either player $p$, all
values $a$ and $b$ in a bounded linear order, and every list `ts` of children,
`alphaBetaSoftBestMoveListExamined p a b ts` is at most the length of `ts`, with no assumption on
the window. -/
theorem alphaBetaSoftBestMoveListExamined_le_length (p : Bool) (a b : α)
    (ts : List (GameTree α)) :
    alphaBetaSoftBestMoveListExamined p a b ts ≤ ts.length := by
  induction ts generalizing a b with
  | nil => simp [alphaBetaSoftBestMoveListExamined]
  | cons t ts ih =>
      cases p
      · rw [alphaBetaSoftBestMoveListExamined_false_cons]
        split_ifs <;> simp_all
      · rw [alphaBetaSoftBestMoveListExamined_true_cons]
        split_ifs <;> simp_all

/-- **The maximizer's scan examines a prefix, and the result says which.** For all $a$ and $b$ in a
bounded linear order and every list `ts` of children, a `none` result from
`alphaBetaSoftBestMoveList true a b ts` means the scan examined the whole list. A result `some (i,
m)` means the kept index $i$ is inside the examined prefix, the prefix is the whole list when $m <
b$, and the prefix stops immediately after the kept child, at $i + 1$ children, when $b \le m$. No
correctness assumption is needed here: the count and the scan make the same decisions by
construction. -/
theorem alphaBetaSoftBestMoveListExamined_true (a b : α) (ts : List (GameTree α)) :
    ((alphaBetaSoftBestMoveList true a b ts).ret = none →
        alphaBetaSoftBestMoveListExamined true a b ts = ts.length) ∧
      ∀ i m, (alphaBetaSoftBestMoveList true a b ts).ret = some (i, m) →
        i < alphaBetaSoftBestMoveListExamined true a b ts ∧
          (m < b → alphaBetaSoftBestMoveListExamined true a b ts = ts.length) ∧
          (b ≤ m → alphaBetaSoftBestMoveListExamined true a b ts = i + 1) := by
  induction ts generalizing a with
  | nil => simp [alphaBetaSoftBestMoveList, alphaBetaSoftBestMoveListExamined]
  | cons t ts ih =>
      rw [alphaBetaSoftBestMoveList_true_cons_ret,
        alphaBetaSoftBestMoveListExamined_true_cons]
      by_cases hbeat : a < (alphaBetaSoft false a b t).ret
      · rw [ite_eq_left hbeat, ite_eq_left hbeat]
        by_cases hcut : b ≤ (alphaBetaSoft false a b t).ret
        · rw [ite_eq_left hcut, ite_eq_left hcut]
          refine ⟨by simp, ?_⟩
          intro i m h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp, fun hmb => absurd (hmb.trans_le hcut) (lt_irrefl _), fun _ => rfl⟩
        · rw [ite_eq_right hcut, ite_eq_right hcut]
          cases hrec :
              (alphaBetaSoftBestMoveList true (alphaBetaSoft false a b t).ret b ts).ret with
          | none =>
              have hlen := (ih (a := (alphaBetaSoft false a b t).ret)).1 hrec
              refine ⟨by simp, ?_⟩
              intro i m h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [hlen, lt_of_not_ge hcut]
          | some p =>
              obtain ⟨i, m⟩ := p
              have hih := (ih (a := (alphaBetaSoft false a b t).ret)).2 i m hrec
              refine ⟨by simp, ?_⟩
              intro j n h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by omega, fun hmb => by simp [hih.2.1 hmb],
                fun hbm => by rw [hih.2.2 hbm]⟩
      · rw [ite_eq_right hbeat, ite_eq_right hbeat]
        cases hrec : (alphaBetaSoftBestMoveList true a b ts).ret with
        | none =>
            have hlen := (ih (a := a)).1 hrec
            simp [hlen]
        | some p =>
            obtain ⟨i, m⟩ := p
            have hih := (ih (a := a)).2 i m hrec
            refine ⟨by simp, ?_⟩
            intro j n h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by omega, fun hmb => by simp [hih.2.1 hmb],
              fun hbm => by rw [hih.2.2 hbm]⟩

/-- **The minimizer's scan examines a prefix, and the result says which.** For all $a$ and $b$ in a
bounded linear order and every list `ts` of children, a `none` result from
`alphaBetaSoftBestMoveList false a b ts` means the scan examined the whole list. A result `some (i,
m)` means $i$ is inside the examined prefix, the prefix is the whole list when $a < m$, and it stops
immediately after the kept child when $m \le a$. -/
theorem alphaBetaSoftBestMoveListExamined_false (a b : α) (ts : List (GameTree α)) :
    ((alphaBetaSoftBestMoveList false a b ts).ret = none →
        alphaBetaSoftBestMoveListExamined false a b ts = ts.length) ∧
      ∀ i m, (alphaBetaSoftBestMoveList false a b ts).ret = some (i, m) →
        i < alphaBetaSoftBestMoveListExamined false a b ts ∧
          (a < m → alphaBetaSoftBestMoveListExamined false a b ts = ts.length) ∧
          (m ≤ a → alphaBetaSoftBestMoveListExamined false a b ts = i + 1) := by
  induction ts generalizing b with
  | nil => simp [alphaBetaSoftBestMoveList, alphaBetaSoftBestMoveListExamined]
  | cons t ts ih =>
      rw [alphaBetaSoftBestMoveList_false_cons_ret,
        alphaBetaSoftBestMoveListExamined_false_cons]
      by_cases hbeat : (alphaBetaSoft true a b t).ret < b
      · rw [ite_eq_left hbeat, ite_eq_left hbeat]
        by_cases hcut : (alphaBetaSoft true a b t).ret ≤ a
        · rw [ite_eq_left hcut, ite_eq_left hcut]
          refine ⟨by simp, ?_⟩
          intro i m h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp, fun ham => absurd (hcut.trans_lt ham) (lt_irrefl _), fun _ => rfl⟩
        · rw [ite_eq_right hcut, ite_eq_right hcut]
          cases hrec :
              (alphaBetaSoftBestMoveList false a (alphaBetaSoft true a b t).ret ts).ret with
          | none =>
              have hlen := (ih (b := (alphaBetaSoft true a b t).ret)).1 hrec
              refine ⟨by simp, ?_⟩
              intro i m h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [hlen, lt_of_not_ge hcut]
          | some p =>
              obtain ⟨i, m⟩ := p
              have hih := (ih (b := (alphaBetaSoft true a b t).ret)).2 i m hrec
              refine ⟨by simp, ?_⟩
              intro j n h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by omega, fun ham => by simp [hih.2.1 ham],
                fun hma => by rw [hih.2.2 hma]⟩
      · rw [ite_eq_right hbeat, ite_eq_right hbeat]
        cases hrec : (alphaBetaSoftBestMoveList false a b ts).ret with
        | none =>
            have hlen := (ih (b := b)).1 hrec
            simp [hlen]
        | some p =>
            obtain ⟨i, m⟩ := p
            have hih := (ih (b := b)).2 i m hrec
            refine ⟨by simp, ?_⟩
            intro j n h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by omega, fun ham => by simp [hih.2.1 ham],
              fun hma => by rw [hih.2.2 hma]⟩

/-- **The kept child is best among the children the maximizer examined.** Let $a < b$ in a bounded
linear order, and suppose `alphaBetaSoftBestMoveList true a b ts` returns `some (i, m)`. Then the
child at index $i$ has a minimax value, with the minimizer to move, at least as large as every child
in the examined prefix. This holds in every window, cutoff included: earlier children are strictly
worse, later examined children exist only when there was no cutoff, and the specification already
bounds the whole list in that case. It claims nothing about the suffix after a cutoff. -/
theorem alphaBetaSoftBestMoveList_true_examined_le {a b : α} {ts : List (GameTree α)}
    {i : ℕ} {m : α} (hab : a < b)
    (h : (alphaBetaSoftBestMoveList true a b ts).ret = some (i, m)) :
    ∃ t, ts[i]? = some t ∧ ∀ j u,
      j < alphaBetaSoftBestMoveListExamined true a b ts → ts[j]? = some u →
        minimax false u ≤ minimax false t := by
  have hspec := alphaBetaSoftBestMoveList_true_spec ts hab
  rw [h] at hspec
  obtain ⟨-, t, ht, hmt, hbefore, hexhaust⟩ := hspec
  have hexamined := (alphaBetaSoftBestMoveListExamined_true a b ts).2 i m h
  refine ⟨t, ht, ?_⟩
  intro j u hj hu
  by_cases hji : j < i
  · exact (hbefore j u hji hu).le.trans hmt
  · by_cases hmb : m < b
    · exact ((hexhaust hmb).2 u (List.mem_of_getElem? hu)).trans hmt
    · have hcut := hexamined.2.2 (le_of_not_gt hmb)
      have hjeq : j = i := by omega
      subst hjeq
      rw [ht] at hu
      simp only [Option.some.injEq] at hu
      exact le_of_eq (congrArg (minimax false) hu.symm)

/-- **The kept child is best among the children the minimizer examined.** Let $a < b$ in a bounded
linear order, and suppose `alphaBetaSoftBestMoveList false a b ts` returns `some (i, m)`. Then the
child at index $i$ has a minimax value, with the maximizer to move, at most that of every child in
the examined prefix, with nothing claimed about the suffix after a cutoff. -/
theorem alphaBetaSoftBestMoveList_false_le_examined {a b : α} {ts : List (GameTree α)}
    {i : ℕ} {m : α} (hab : a < b)
    (h : (alphaBetaSoftBestMoveList false a b ts).ret = some (i, m)) :
    ∃ t, ts[i]? = some t ∧ ∀ j u,
      j < alphaBetaSoftBestMoveListExamined false a b ts → ts[j]? = some u →
        minimax true t ≤ minimax true u := by
  have hspec := alphaBetaSoftBestMoveList_false_spec ts hab
  rw [h] at hspec
  obtain ⟨-, t, ht, hmt, hbefore, hexhaust⟩ := hspec
  have hexamined := (alphaBetaSoftBestMoveListExamined_false a b ts).2 i m h
  refine ⟨t, ht, ?_⟩
  intro j u hj hu
  by_cases hji : j < i
  · exact hmt.trans (hbefore j u hji hu).le
  · by_cases ham : a < m
    · exact hmt.trans ((hexhaust ham).2 u (List.mem_of_getElem? hu))
    · have hcut := hexamined.2.2 (le_of_not_gt ham)
      have hjeq : j = i := by omega
      subst hjeq
      rw [ht] at hu
      simp only [Option.some.injEq] at hu
      exact le_of_eq (congrArg (minimax true) hu)

/-! ## The same search, carrying an index

The scan looks like a new algorithm only until it's set beside `alphaBetaSoftList`. Its bound in
hand is the fail-soft scan's effective bound, `max m a` for the maximizer, so both searches call
the same children in the same windows. One induction gives the leaf count and the score together,
because the cases that decide each are the same cases. -/

private theorem alphaBetaSoftBestMoveList_true_cons_time (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList true a b (t :: ts)).time =
      (alphaBetaSoft false a b t).time +
        if a < (alphaBetaSoft false a b t).ret then
          if b ≤ (alphaBetaSoft false a b t).ret then 0
          else (alphaBetaSoftBestMoveList true (alphaBetaSoft false a b t).ret b ts).time
        else (alphaBetaSoftBestMoveList true a b ts).time := by
  simp only [alphaBetaSoftBestMoveList, TimeM.time_bind]
  split_ifs <;> simp

private theorem alphaBetaSoftBestMoveList_false_cons_time (a b : α) (t : GameTree α)
    (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList false a b (t :: ts)).time =
      (alphaBetaSoft true a b t).time +
        if (alphaBetaSoft true a b t).ret < b then
          if (alphaBetaSoft true a b t).ret ≤ a then 0
          else (alphaBetaSoftBestMoveList false a (alphaBetaSoft true a b t).ret ts).time
        else (alphaBetaSoftBestMoveList false a b ts).time := by
  simp only [alphaBetaSoftBestMoveList, TimeM.time_bind]
  split_ifs <;> simp

private theorem alphaBetaSoftBestMoveList_true_eq_alphaBetaSoftList {b : α}
    (ts : List (GameTree α)) {a m : α} (h : max m a < b) :
    (alphaBetaSoftBestMoveList true (max m a) b ts).time =
        (alphaBetaSoftList true a b m ts).time ∧
      (alphaBetaSoftBestMoveList true (max m a) b ts).ret.map Prod.snd =
        if max m a < (alphaBetaSoftList true a b m ts).ret
        then some (alphaBetaSoftList true a b m ts).ret else none := by
  induction ts generalizing a m with
  | nil => simp [alphaBetaSoftBestMoveList, alphaBetaSoftList]
  | cons t ts ih =>
      have hsoftret : (alphaBetaSoftList true a b m (t :: ts)).ret =
          if b ≤ max m (alphaBetaSoft false (max m a) b t).ret
          then max m (alphaBetaSoft false (max m a) b t).ret
          else (alphaBetaSoftList true a b
            (max m (alphaBetaSoft false (max m a) b t).ret) ts).ret := by
        simp only [alphaBetaSoftList, TimeM.ret_bind]
        split_ifs <;> simp
      have hsofttime : (alphaBetaSoftList true a b m (t :: ts)).time =
          (alphaBetaSoft false (max m a) b t).time +
            if b ≤ max m (alphaBetaSoft false (max m a) b t).ret then 0
            else (alphaBetaSoftList true a b
              (max m (alphaBetaSoft false (max m a) b t).ret) ts).time := by
        simp only [alphaBetaSoftList, TimeM.time_bind]
        split_ifs <;> simp
      rw [hsoftret, hsofttime, alphaBetaSoftBestMoveList_true_cons_ret,
        alphaBetaSoftBestMoveList_true_cons_time]
      by_cases hbeat : max m a < (alphaBetaSoft false (max m a) b t).ret
      · rw [ite_eq_left hbeat, ite_eq_left hbeat]
        have hm : max m (alphaBetaSoft false (max m a) b t).ret =
            (alphaBetaSoft false (max m a) b t).ret :=
          max_eq_right ((le_max_left m a).trans hbeat.le)
        rw [hm]
        by_cases hcut : b ≤ (alphaBetaSoft false (max m a) b t).ret
        · simp only [ite_eq_left hcut, ite_eq_left hbeat]
          exact ⟨trivial, rfl⟩
        · simp only [ite_eq_right hcut]
          have hbound : max (alphaBetaSoft false (max m a) b t).ret a =
              (alphaBetaSoft false (max m a) b t).ret :=
            max_eq_left ((le_max_right m a).trans hbeat.le)
          have hih := ih (a := a) (m := (alphaBetaSoft false (max m a) b t).ret)
            (by rw [hbound]; exact lt_of_not_ge hcut)
          rw [hbound] at hih
          obtain ⟨htime, hmap⟩ := hih
          refine ⟨by rw [htime], ?_⟩
          have hge : (alphaBetaSoft false (max m a) b t).ret ≤
              (alphaBetaSoftList true a b (alphaBetaSoft false (max m a) b t).ret ts).ret :=
            le_alphaBetaSoftList_true _ _ _ _
          rw [ite_eq_left (hbeat.trans_le hge)]
          cases hrec :
              (alphaBetaSoftBestMoveList true (alphaBetaSoft false (max m a) b t).ret b ts).ret with
          | none =>
              rw [hrec] at hmap
              simp only [Option.map_none] at hmap
              by_cases hlt : (alphaBetaSoft false (max m a) b t).ret <
                  (alphaBetaSoftList true a b (alphaBetaSoft false (max m a) b t).ret ts).ret
              · rw [ite_eq_left hlt] at hmap; cases hmap
              · have heq := le_antisymm hge (le_of_not_gt hlt)
                simp only [Option.map_some]
                congr 1
          | some p =>
              obtain ⟨i, n⟩ := p
              rw [hrec] at hmap
              simp only [Option.map_some] at hmap
              by_cases hlt : (alphaBetaSoft false (max m a) b t).ret <
                  (alphaBetaSoftList true a b (alphaBetaSoft false (max m a) b t).ret ts).ret
              · rw [ite_eq_left hlt] at hmap
                simp only [Option.some.injEq] at hmap
                simp only [Option.map_some]
                congr 1
              · rw [ite_eq_right hlt] at hmap; cases hmap
      · rw [ite_eq_right hbeat, ite_eq_right hbeat]
        have hmax : max m (alphaBetaSoft false (max m a) b t).ret ≤ max m a :=
          max_le (le_max_left _ _) (le_of_not_gt hbeat)
        have hbound : max (max m (alphaBetaSoft false (max m a) b t).ret) a = max m a := by
          order_grind
        have hnotcut : ¬b ≤ max m (alphaBetaSoft false (max m a) b t).ret :=
          fun hc => absurd (hc.trans hmax) (not_le_of_gt h)
        simp only [ite_eq_right hnotcut]
        have hih := ih (a := a) (m := max m (alphaBetaSoft false (max m a) b t).ret)
          (by rw [hbound]; exact h)
        rw [hbound] at hih
        obtain ⟨htime, hmap⟩ := hih
        refine ⟨by rw [htime], ?_⟩
        cases hrec : (alphaBetaSoftBestMoveList true (max m a) b ts).ret with
        | none =>
            rw [hrec] at hmap; exact hmap
        | some p =>
            obtain ⟨i, n⟩ := p
            rw [hrec] at hmap
            simpa using hmap

private theorem alphaBetaSoftBestMoveList_false_eq_alphaBetaSoftList {a : α}
    (ts : List (GameTree α)) {b m : α} (h : a < min m b) :
    (alphaBetaSoftBestMoveList false a (min m b) ts).time =
        (alphaBetaSoftList false a b m ts).time ∧
      (alphaBetaSoftBestMoveList false a (min m b) ts).ret.map Prod.snd =
        if (alphaBetaSoftList false a b m ts).ret < min m b
        then some (alphaBetaSoftList false a b m ts).ret else none := by
  induction ts generalizing b m with
  | nil => simp [alphaBetaSoftBestMoveList, alphaBetaSoftList]
  | cons t ts ih =>
      have hsoftret : (alphaBetaSoftList false a b m (t :: ts)).ret =
          if min m (alphaBetaSoft true a (min m b) t).ret ≤ a
          then min m (alphaBetaSoft true a (min m b) t).ret
          else (alphaBetaSoftList false a b
            (min m (alphaBetaSoft true a (min m b) t).ret) ts).ret := by
        simp only [alphaBetaSoftList, TimeM.ret_bind]
        split_ifs <;> simp
      have hsofttime : (alphaBetaSoftList false a b m (t :: ts)).time =
          (alphaBetaSoft true a (min m b) t).time +
            if min m (alphaBetaSoft true a (min m b) t).ret ≤ a then 0
            else (alphaBetaSoftList false a b
              (min m (alphaBetaSoft true a (min m b) t).ret) ts).time := by
        simp only [alphaBetaSoftList, TimeM.time_bind]
        split_ifs <;> simp
      rw [hsoftret, hsofttime, alphaBetaSoftBestMoveList_false_cons_ret,
        alphaBetaSoftBestMoveList_false_cons_time]
      by_cases hbeat : (alphaBetaSoft true a (min m b) t).ret < min m b
      · rw [ite_eq_left hbeat, ite_eq_left hbeat]
        have hm : min m (alphaBetaSoft true a (min m b) t).ret =
            (alphaBetaSoft true a (min m b) t).ret :=
          min_eq_right (hbeat.le.trans (min_le_left m b))
        rw [hm]
        by_cases hcut : (alphaBetaSoft true a (min m b) t).ret ≤ a
        · simp only [ite_eq_left hcut, ite_eq_left hbeat]
          exact ⟨trivial, rfl⟩
        · simp only [ite_eq_right hcut]
          have hbound : min (alphaBetaSoft true a (min m b) t).ret b =
              (alphaBetaSoft true a (min m b) t).ret :=
            min_eq_left (hbeat.le.trans (min_le_right m b))
          have hih := ih (b := b) (m := (alphaBetaSoft true a (min m b) t).ret)
            (by rw [hbound]; exact lt_of_not_ge hcut)
          rw [hbound] at hih
          obtain ⟨htime, hmap⟩ := hih
          refine ⟨by rw [htime], ?_⟩
          have hle : (alphaBetaSoftList false a b (alphaBetaSoft true a (min m b) t).ret ts).ret ≤
              (alphaBetaSoft true a (min m b) t).ret :=
            alphaBetaSoftList_false_le _ _ _ _
          rw [ite_eq_left (hle.trans_lt hbeat)]
          cases hrec :
              (alphaBetaSoftBestMoveList false a (alphaBetaSoft true a (min m b) t).ret ts).ret with
          | none =>
              rw [hrec] at hmap
              simp only [Option.map_none] at hmap
              by_cases hlt : (alphaBetaSoftList false a b
                  (alphaBetaSoft true a (min m b) t).ret ts).ret <
                  (alphaBetaSoft true a (min m b) t).ret
              · rw [ite_eq_left hlt] at hmap; cases hmap
              · have heq := le_antisymm (le_of_not_gt hlt) hle
                simp only [Option.map_some]
                congr 1
          | some p =>
              obtain ⟨i, n⟩ := p
              rw [hrec] at hmap
              simp only [Option.map_some] at hmap
              by_cases hlt : (alphaBetaSoftList false a b
                  (alphaBetaSoft true a (min m b) t).ret ts).ret <
                  (alphaBetaSoft true a (min m b) t).ret
              · rw [ite_eq_left hlt] at hmap
                simp only [Option.some.injEq] at hmap
                simp only [Option.map_some]
                congr 1
              · rw [ite_eq_right hlt] at hmap; cases hmap
      · rw [ite_eq_right hbeat, ite_eq_right hbeat]
        have hmin : min m b ≤ min m (alphaBetaSoft true a (min m b) t).ret :=
          le_min (min_le_left _ _) (le_of_not_gt hbeat)
        have hbound : min (min m (alphaBetaSoft true a (min m b) t).ret) b = min m b := by
          order_grind
        have hnotcut : ¬min m (alphaBetaSoft true a (min m b) t).ret ≤ a :=
          fun hc => absurd (hmin.trans hc) (not_le_of_gt h)
        simp only [ite_eq_right hnotcut]
        have hih := ih (b := b) (m := min m (alphaBetaSoft true a (min m b) t).ret)
          (by rw [hbound]; exact h)
        rw [hbound] at hih
        obtain ⟨htime, hmap⟩ := hih
        refine ⟨by rw [htime], ?_⟩
        cases hrec : (alphaBetaSoftBestMoveList false a (min m b) ts).ret with
        | none =>
            rw [hrec] at hmap; exact hmap
        | some p =>
            obtain ⟨i, n⟩ := p
            rw [hrec] at hmap
            simpa using hmap

/-- **Remembering the maximizer's move costs no leaves.** Let `ts` be a list of children over a
bounded linear order, let $m$ be an accumulator for `alphaBetaSoftList`, and suppose $\max(m, a) <
b$. Then the best-move scan started at the effective bound $\max(m, a)$ evaluates exactly as many
leaves as `alphaBetaSoftList true a b m ts`. The two searches call the same children in the same
windows and stop at the same child, so the scan isn't a second pass that happens to be correct; it's
the fail-soft search carrying an index. -/
theorem alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList {a b m : α}
    (ts : List (GameTree α))
    (h : max m a < b) :
    (alphaBetaSoftBestMoveList true (max m a) b ts).time =
      (alphaBetaSoftList true a b m ts).time :=
  (alphaBetaSoftBestMoveList_true_eq_alphaBetaSoftList ts h).1

/-- **A kept maximizing score is the fail-soft result.** Under the hypotheses of
`alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList`, the score half of the best-move scan's
result is `some` of the `alphaBetaSoftList true a b m ts` result when that result beats the
effective bound $\max(m, a)$, and `none` otherwise. The `none` case is where the two functions
genuinely differ in what they report: the fail-soft accumulator may still hold a sharper bound at or
below $\max(m, a)$, and the scan, which was asked for a move that improves on the bound, has no move
to give. -/
theorem alphaBetaSoftBestMoveList_true_map_snd {a b m : α} (ts : List (GameTree α))
    (h : max m a < b) :
    (alphaBetaSoftBestMoveList true (max m a) b ts).ret.map Prod.snd =
      if max m a < (alphaBetaSoftList true a b m ts).ret
      then some (alphaBetaSoftList true a b m ts).ret else none :=
  (alphaBetaSoftBestMoveList_true_eq_alphaBetaSoftList ts h).2

/-- **Remembering the minimizer's move costs no leaves.** Let `ts` be a list of children over a
bounded linear order, let $m$ be an accumulator for `alphaBetaSoftList`, and suppose $a < \min(m,
b)$. Then the best-move scan started at the effective bound $\min(m, b)$ evaluates exactly as many
leaves as `alphaBetaSoftList false a b m ts`. -/
theorem alphaBetaSoftBestMoveList_false_time_eq_alphaBetaSoftList {a b m : α}
    (ts : List (GameTree α))
    (h : a < min m b) :
    (alphaBetaSoftBestMoveList false a (min m b) ts).time =
      (alphaBetaSoftList false a b m ts).time :=
  (alphaBetaSoftBestMoveList_false_eq_alphaBetaSoftList ts h).1

/-- **A kept minimizing score is the fail-soft result.** Under the hypotheses of
`alphaBetaSoftBestMoveList_false_time_eq_alphaBetaSoftList`, the score half of the best-move scan's
result is `some` of the `alphaBetaSoftList false a b m ts` result when that result beats the
effective bound $\min(m, b)$, and `none` otherwise. -/
theorem alphaBetaSoftBestMoveList_false_map_snd {a b m : α} (ts : List (GameTree α))
    (h : a < min m b) :
    (alphaBetaSoftBestMoveList false a (min m b) ts).ret.map Prod.snd =
      if (alphaBetaSoftList false a b m ts).ret < min m b
      then some (alphaBetaSoftList false a b m ts).ret else none :=
  (alphaBetaSoftBestMoveList_false_eq_alphaBetaSoftList ts h).2

/-- **The best-move scan evaluates at most as many leaves as its children have.** For either
player $p$, all values $a$ and $b$ in a bounded linear order, and every list `ts` of children,
`alphaBetaSoftBestMoveList p a b ts` evaluates at most `leavesList ts` leaves. Unlike the equalities
above, this needs no assumption on the window, so crossed windows are covered too. -/
theorem alphaBetaSoftBestMoveList_time_le (p : Bool) (a b : α) (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList p a b ts).time ≤ leavesList ts := by
  induction ts generalizing a b with
  | nil => simp [alphaBetaSoftBestMoveList, leavesList]
  | cons t ts ih =>
      cases p
      · rw [alphaBetaSoftBestMoveList_false_cons_time]
        simp only [leavesList]
        have h1 := alphaBetaSoft_time_le true a b t
        have h2 := ih (a := a) (b := b)
        have h3 := ih (a := a) (b := (alphaBetaSoft true a b t).ret)
        split_ifs <;> omega
      · rw [alphaBetaSoftBestMoveList_true_cons_time]
        simp only [leavesList]
        have h1 := alphaBetaSoft_time_le false a b t
        have h2 := ih (a := a) (b := b)
        have h3 := ih (a := (alphaBetaSoft false a b t).ret) (b := b)
        split_ifs <;> omega

/-! ## Best moves in the full window

A full-window scan still answers `none` in one honest case for a nonempty list: every child is at
the boundary, so nothing strictly beats the initial bound. The wrappers below supply the first
child in exactly that case and do nothing else. -/

/-- **The first optimal move in a list of children.** For the maximizer, `IsFirstBestMove true ts i
m` says the child at index $i$ exists, $m$ is its minimax value with the minimizer to move, that
value equals `minimaxList true ts`, every earlier child is worth strictly less than $m$, and no
child is worth more. The minimizer's clause is the dual. The strictness for earlier children is what
pins down ties, so at most one index can satisfy this for a given player and list. -/
def IsFirstBestMove : Bool → List (GameTree α) → ℕ → α → Prop
  | true, ts, i, m =>
      ∃ t, ts[i]? = some t ∧ m = minimax false t ∧ minimax false t = minimaxList true ts ∧
        (∀ j u, j < i → ts[j]? = some u → minimax false u < m) ∧
        ∀ u ∈ ts, minimax false u ≤ m
  | false, ts, i, m =>
      ∃ t, ts[i]? = some t ∧ m = minimax true t ∧ minimax true t = minimaxList false ts ∧
        (∀ j u, j < i → ts[j]? = some u → m < minimax true u) ∧
        ∀ u ∈ ts, m ≤ minimax true u

/-- **The best move in a list of children, from one full-window fail-soft search.** For a player $p$
and a nonempty list of children over a bounded linear order, `bestMoveList p` runs
`alphaBetaSoftBestMoveList p ⊥ ⊤` and returns its index and score, with the boundary fallback
below; the empty list gives `none`. The
children aren't searched independently at full width, since the scan narrows each child's window by
what the earlier children established, which is where the pruning happens. One fallback is needed
and it's the honest one: when every child is worth $\bot$ the maximizer's scan finds nothing that
strictly beats $\bot$, dually for the minimizer at $\top$, and then the first child is returned with
that boundary value. Keeping the fallback to exactly this case is what leaves the first-optimal tie
rule true at the boundary too. -/
def bestMoveList : Bool → List (GameTree α) → TimeM ℕ (Option (ℕ × α))
  | _, [] => pure none
  | true, t :: ts => do
      let r ← alphaBetaSoftBestMoveList true ⊥ ⊤ (t :: ts)
      pure (some (r.getD (0, ⊥)))
  | false, t :: ts => do
      let r ← alphaBetaSoftBestMoveList false ⊥ ⊤ (t :: ts)
      pure (some (r.getD (0, ⊤)))

private theorem alphaBetaSoftBestMoveList_true_top (b : α) (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList true ⊤ b ts).ret = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [alphaBetaSoftBestMoveList_true_cons_ret, ite_eq_right (not_lt_of_ge le_top), ih]

private theorem alphaBetaSoftBestMoveList_false_bot (a : α) (ts : List (GameTree α)) :
    (alphaBetaSoftBestMoveList false a ⊥ ts).ret = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [alphaBetaSoftBestMoveList_false_cons_ret, ite_eq_right (not_lt_of_ge bot_le), ih]

private theorem eq_of_not_bot_lt_top (h : ¬(⊥ : α) < ⊤) (x y : α) : x = y := by
  have htop : (⊥ : α) = ⊤ := le_antisymm le_top (le_of_not_gt h)
  exact le_antisymm (le_top.trans_eq htop.symm |>.trans bot_le)
    (le_top.trans_eq htop.symm |>.trans bot_le)

private theorem bestMoveList_true_spec {ts : List (GameTree α)} {i : ℕ} {m : α}
    (h : (bestMoveList true ts).ret = some (i, m)) : IsFirstBestMove true ts i m := by
  cases ts with
  | nil => simp [bestMoveList] at h
  | cons t ts =>
      simp only [bestMoveList, TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at h
      by_cases hbot : (⊥ : α) < ⊤
      · have hspec := alphaBetaSoftBestMoveList_true_spec (t :: ts) hbot
        cases hrec : (alphaBetaSoftBestMoveList true ⊥ ⊤ (t :: ts)).ret with
        | none =>
            rw [hrec] at hspec
            simp only [hrec, Option.getD_none, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ht : minimax false t = ⊥ := le_antisymm (hspec t (by simp)) bot_le
            refine ⟨t, by simp, ht.symm, ?_, fun j _ hj => by omega, hspec⟩
            exact le_antisymm (minimaxList_true_le_iff.1 le_rfl _ (by simp))
              (minimaxList_true_le_iff.2 fun u hu => ht ▸ hspec u hu)
        | some p =>
            obtain ⟨j, n⟩ := p
            rw [hrec] at hspec
            simp only [hrec, Option.getD_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨-, u, hu, hmu, hbefore, hexhaust⟩ := hspec
            by_cases hmtop : n < ⊤
            · obtain ⟨hmexact, hall⟩ := hexhaust hmtop
              exact ⟨u, hu, hmexact,
                le_antisymm (minimaxList_true_le_iff.1 le_rfl _ (List.mem_of_getElem? hu))
                  (hmexact ▸ minimaxList_true_le_iff.2 hall), hbefore, hall⟩
            · have htop : n = ⊤ := le_antisymm le_top (le_of_not_gt hmtop)
              have huval : minimax false u = ⊤ := le_antisymm le_top (htop ▸ hmu)
              refine ⟨u, hu, by rw [htop, huval], ?_, hbefore, fun v _ => htop ▸ le_top⟩
              exact le_antisymm (minimaxList_true_le_iff.1 le_rfl _ (List.mem_of_getElem? hu))
                (huval ▸ le_top)
      · have htop : (⊥ : α) = ⊤ := le_antisymm le_top (le_of_not_gt hbot)
        have hnone : (alphaBetaSoftBestMoveList true ⊥ ⊤ (t :: ts)).ret = none := by
          rw [htop]; exact alphaBetaSoftBestMoveList_true_top ⊤ (t :: ts)
        simp only [hnone, Option.getD_none, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨t, by simp, eq_of_not_bot_lt_top hbot _ _, eq_of_not_bot_lt_top hbot _ _,
          fun j _ hj => by omega, fun u _ => le_of_eq (eq_of_not_bot_lt_top hbot _ _)⟩

private theorem bestMoveList_false_spec {ts : List (GameTree α)} {i : ℕ} {m : α}
    (h : (bestMoveList false ts).ret = some (i, m)) : IsFirstBestMove false ts i m := by
  cases ts with
  | nil => simp [bestMoveList] at h
  | cons t ts =>
      simp only [bestMoveList, TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at h
      by_cases hbot : (⊥ : α) < ⊤
      · have hspec := alphaBetaSoftBestMoveList_false_spec (t :: ts) hbot
        cases hrec : (alphaBetaSoftBestMoveList false ⊥ ⊤ (t :: ts)).ret with
        | none =>
            rw [hrec] at hspec
            simp only [hrec, Option.getD_none, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ht : minimax true t = ⊤ := le_antisymm le_top (hspec t (by simp))
            refine ⟨t, by simp, ht.symm, ?_, fun j _ hj => by omega, hspec⟩
            exact le_antisymm (le_minimaxList_false_iff.2 fun u hu => ht ▸ hspec u hu)
              (le_minimaxList_false_iff.1 le_rfl _ (by simp))
        | some p =>
            obtain ⟨j, n⟩ := p
            rw [hrec] at hspec
            simp only [hrec, Option.getD_some, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨-, u, hu, hmu, hbefore, hexhaust⟩ := hspec
            by_cases hmbot : ⊥ < n
            · obtain ⟨hmexact, hall⟩ := hexhaust hmbot
              exact ⟨u, hu, hmexact,
                le_antisymm (hmexact ▸ le_minimaxList_false_iff.2 hall)
                  (le_minimaxList_false_iff.1 le_rfl _ (List.mem_of_getElem? hu)), hbefore, hall⟩
            · have hbot' : n = ⊥ := le_antisymm (le_of_not_gt hmbot) bot_le
              have huval : minimax true u = ⊥ := le_antisymm (hbot' ▸ hmu) bot_le
              refine ⟨u, hu, by rw [hbot', huval], ?_, hbefore, fun v _ => hbot' ▸ bot_le⟩
              exact le_antisymm (huval ▸ bot_le)
                (le_minimaxList_false_iff.1 le_rfl _ (List.mem_of_getElem? hu))
      · have htop : (⊥ : α) = ⊤ := le_antisymm le_top (le_of_not_gt hbot)
        have hnone : (alphaBetaSoftBestMoveList false ⊥ ⊤ (t :: ts)).ret = none := by
          rw [← htop]; exact alphaBetaSoftBestMoveList_false_bot ⊥ (t :: ts)
        simp only [hnone, Option.getD_none, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨t, by simp, eq_of_not_bot_lt_top hbot _ _, eq_of_not_bot_lt_top hbot _ _,
          fun j _ hj => by omega, fun u _ => le_of_eq (eq_of_not_bot_lt_top hbot _ _)⟩

/-- **The full-window fail-soft search returns the first optimal move, for either player.** Let $p$
be the player to move and `ts` a list of children over a bounded linear order, and suppose
`bestMoveList p ts` returns `some (i, m)`. Then `IsFirstBestMove p ts i m` holds, and in particular
$m$ is the kept child's exact minimax value rather than a bound on it. That's the step the
general-window specification couldn't take: a cutoff in the full window can only happen at $\top$
for the maximizer, where a lower bound on a value is already the value, and dually at $\bot$ for the
minimizer. The degenerate order with $\bot = \top$ is included. Derived here. -/
theorem bestMoveList_spec {p : Bool} {ts : List (GameTree α)} {i : ℕ} {m : α}
    (h : (bestMoveList p ts).ret = some (i, m)) : IsFirstBestMove p ts i m := by
  cases p
  · exact bestMoveList_false_spec h
  · exact bestMoveList_true_spec h

/-- **Only the empty list has no best move.** For either player $p$ and every list `ts` of children
over a bounded linear order, `bestMoveList p ts` returns `none` exactly when `ts` is empty. -/
theorem bestMoveList_ret_eq_none_iff {p : Bool} {ts : List (GameTree α)} :
    (bestMoveList p ts).ret = none ↔ ts = [] := by
  cases p <;> cases ts <;> simp [bestMoveList]

/-- **A nonempty list of children has a first optimal move, and the search finds it.** For either
player $p$ and every nonempty list `ts` of children over a bounded linear order, there are an index
$i$ and a value $m$ with `bestMoveList p ts` returning `some (i, m)` and `IsFirstBestMove p ts i m`
holding. -/
theorem exists_bestMoveList {p : Bool} {ts : List (GameTree α)} (h : ts ≠ []) :
    ∃ i m, (bestMoveList p ts).ret = some (i, m) ∧ IsFirstBestMove p ts i m := by
  cases hr : (bestMoveList p ts).ret with
  | none => exact absurd (bestMoveList_ret_eq_none_iff.mp hr) h
  | some q =>
      obtain ⟨i, m⟩ := q
      exact ⟨i, m, rfl, bestMoveList_spec hr⟩

/-- **The score of a best move is the value of the list.** If `bestMoveList p ts` returns `some (i,
m)` for a player $p$ and a list `ts` of children over a bounded linear order, then $m$ equals
`minimaxList p ts`. -/
theorem bestMoveList_snd {p : Bool} {ts : List (GameTree α)} {i : ℕ} {m : α}
    (h : (bestMoveList p ts).ret = some (i, m)) : m = minimaxList p ts := by
  cases p
  · obtain ⟨t, -, hm, ht, -, -⟩ := bestMoveList_spec h
    exact hm.trans ht
  · obtain ⟨t, -, hm, ht, -, -⟩ := bestMoveList_spec h
    exact hm.trans ht

/-- **The full-window best move costs exactly the fail-soft search of the node.** Let $p$ be either
player, let `ts` be a list of children over a bounded linear order, and suppose $\bot < \top$. Then
`bestMoveList p ts` evaluates as many leaves as `alphaBetaSoft p ⊥ ⊤ (.node ts)`. The hypothesis is
needed: in the degenerate order with $\bot = \top$, on a nonempty list the fail-soft accumulator
starts at the cutoff and stops after its first child, while the best-move scan, whose bound nothing
can beat, searches every child. -/
theorem bestMoveList_time_eq_alphaBetaSoft {p : Bool} (h : (⊥ : α) < ⊤) (ts : List (GameTree α)) :
    (bestMoveList p ts).time = (alphaBetaSoft p ⊥ ⊤ (.node ts)).time := by
  cases p
  · cases ts with
    | nil => simp [bestMoveList, alphaBetaSoft, alphaBetaSoftList]
    | cons t ts =>
        have htime := alphaBetaSoftBestMoveList_false_time_eq_alphaBetaSoftList (t :: ts)
          (a := (⊥ : α)) (b := (⊤ : α)) (m := (⊤ : α)) (by simpa using h)
        simpa [bestMoveList, alphaBetaSoft] using htime
  · cases ts with
    | nil => simp [bestMoveList, alphaBetaSoft, alphaBetaSoftList]
    | cons t ts =>
        have htime := alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList (t :: ts)
          (a := (⊥ : α)) (b := (⊤ : α)) (m := (⊥ : α)) (by simpa using h)
        simpa [bestMoveList, alphaBetaSoft] using htime

/-- **The best move in a game tree.** For a player $p$, a leaf gives `none` since there's no move to
make, and an inner node gives `bestMoveList p` of its children, so an empty inner node also gives
`none`. The list functions are where the work is; this is the form a caller holding a whole tree
usually wants. Its cost is the cost of the child searches, and a leaf costs nothing here, unlike a
leaf in `alphaBetaSoft`, because no leaf is evaluated to discover that there's no move. -/
def bestMove (p : Bool) : GameTree α → TimeM ℕ (Option (ℕ × α))
  | .leaf _ => pure none
  | .node ts => bestMoveList p ts

/-- **A best move in a tree is the first optimal move of some node's children.** If `bestMove p t`
returns `some (i, m)` for a player $p$ and a game tree $t$ over a bounded linear order, then $t$ is
an inner node with children `ts` and `IsFirstBestMove p ts i m` holds. -/
theorem bestMove_spec {p : Bool} {t : GameTree α} {i : ℕ} {m : α}
    (h : (bestMove p t).ret = some (i, m)) :
    ∃ ts, t = .node ts ∧ IsFirstBestMove p ts i m := by
  cases t with
  | leaf x => simp [bestMove] at h
  | node ts => exact ⟨ts, rfl, bestMoveList_spec h⟩

/-- **The score of a best move in a tree is the minimax value.** If `bestMove p t` returns `some (i,
m)` for a player $p$ and a tree $t$ over a bounded linear order, then $m$ equals `minimax p t`. -/
theorem bestMove_snd {p : Bool} {t : GameTree α} {i : ℕ} {m : α}
    (h : (bestMove p t).ret = some (i, m)) : m = minimax p t := by
  cases t with
  | leaf x => simp [bestMove] at h
  | node ts =>
      simp only [minimax]
      exact bestMoveList_snd h

/-- **At a node, finding the best move costs exactly the fail-soft search.** Let $p$ be either
player and `ts` a list of children over a bounded linear order with $\bot < \top$. Then `bestMove p
(.node ts)` and `alphaBetaSoft p ⊥ ⊤ (.node ts)` evaluate the same number of leaves. -/
theorem bestMove_node_time_eq_alphaBetaSoft {p : Bool} (h : (⊥ : α) < ⊤) (ts : List (GameTree α)) :
    (bestMove p (.node ts)).time = (alphaBetaSoft p ⊥ ⊤ (.node ts)).time :=
  bestMoveList_time_eq_alphaBetaSoft h ts

/-- **Finding a best move evaluates at most as many leaves as the tree has.** For either player
$p$ and every game tree $t$ over a bounded linear order, `bestMove p t` evaluates at most
`leaves t` leaves, the degenerate order included. -/
theorem bestMove_time_le (p : Bool) (t : GameTree α) : (bestMove p t).time ≤ leaves t := by
  cases t with
  | leaf x => simp [bestMove, leaves]
  | node ts =>
      cases ts with
      | nil => cases p <;> simp [bestMove, bestMoveList, leaves, leavesList]
      | cons u us =>
          cases p <;>
            simp only [bestMove, bestMoveList, TimeM.time_bind, TimeM.time_pure, leaves] <;>
            exact alphaBetaSoftBestMoveList_time_le _ _ _ _

/-! ## Strategies, play, and the principal variation

The definitions in this section that don't mention values take them in a bare type `β`, since a
path, a strategy, and a play don't need an order. -/

variable {β : Type u}

mutual
/-- **Every inner node has a move.** `GameTree.NoEmptyNodes` holds for a leaf, and for an inner node
it asks that the list of children be nonempty and that every child satisfy the same property. Values
need no order for this. The invariant matters only where play has to reach a leaf: an empty inner
node is worth $\bot$ or $\top$ by convention, but there's no leaf for a play of it to reach, so no
honest principal variation exists for such a tree. -/
def GameTree.NoEmptyNodes : GameTree β → Prop
  | .leaf _ => True
  | .node ts => ts ≠ [] ∧ GameTree.NoEmptyNodesList ts

/-- **Every tree in a list has no empty inner node.** This is the list companion of
`GameTree.NoEmptyNodes`, defined by recursion on the list: it holds trivially for the empty list,
whose own emptiness the node clause is responsible for rejecting. -/
def GameTree.NoEmptyNodesList : List (GameTree β) → Prop
  | [] => True
  | t :: ts => t.NoEmptyNodes ∧ GameTree.NoEmptyNodesList ts
end

/-- **The list companion says what the quantifier says.** For every list `ts` of game trees,
`GameTree.NoEmptyNodesList ts` holds exactly when every member of `ts` satisfies
`GameTree.NoEmptyNodes`. -/
theorem GameTree.noEmptyNodesList_iff {ts : List (GameTree β)} :
    GameTree.NoEmptyNodesList ts ↔ ∀ t ∈ ts, t.NoEmptyNodes := by
  induction ts with
  | nil => simp [GameTree.NoEmptyNodesList]
  | cons t ts ih => simp [GameTree.NoEmptyNodesList, ih]

mutual
/-- `GameTree.NoEmptyNodes` is decidable, since the only test besides the recursion is whether a
node's list of children is empty; no decidability on values is needed. -/
instance GameTree.decidableNoEmptyNodes : (t : GameTree β) → Decidable t.NoEmptyNodes
  | .leaf _ => by simp only [GameTree.NoEmptyNodes]; infer_instance
  | .node ts => by
      simp only [GameTree.NoEmptyNodes]
      letI := GameTree.decidableNoEmptyNodesList ts
      infer_instance

/-- `GameTree.NoEmptyNodesList` is decidable, following its recursion through
`GameTree.NoEmptyNodes`. -/
instance GameTree.decidableNoEmptyNodesList :
    (ts : List (GameTree β)) → Decidable (GameTree.NoEmptyNodesList ts)
  | [] => by simp only [GameTree.NoEmptyNodesList]; infer_instance
  | t :: ts => by
      simp only [GameTree.NoEmptyNodesList]
      letI := GameTree.decidableNoEmptyNodes t
      letI := GameTree.decidableNoEmptyNodesList ts
      infer_instance
end

/-- **A sequence of moves that really leads to a leaf.** `PathToLeaf t moves v` says that following
the child indices in `moves` from $t$ reaches a leaf carrying $v$: the empty sequence works at a
leaf, and a move $i$ followed by a path works at a node whose child at index $i$ the rest of the
path finishes. An empty inner node has no path, which is the content of the invariant elsewhere. -/
inductive PathToLeaf : GameTree β → List ℕ → β → Prop
  | leaf (x : β) : PathToLeaf (.leaf x) [] x
  | cons {ts : List (GameTree β)} {i : ℕ} {t : GameTree β} {moves : List ℕ} {v : β}
      (hchild : ts[i]? = some t) (hpath : PathToLeaf t moves v) :
      PathToLeaf (.node ts) (i :: moves) v

/-- **A strategy chooses a child index from the history and the subtree.** A strategy takes the
moves played so far, in order, and the tree in front of it, and names a child index. The history is
part of the input on purpose: a strategy that saw only the current subtree couldn't choose
differently at identical subtrees reached by different routes, and the guarantees below are meant to
hold against every opponent, including one that remembers how the game got where it is. The optimal
strategies happen to ignore the history, and that's a fact about this finite perfect-information
setting rather than an assumption built into the type. -/
def Strategy (β : Type u) := List ℕ → GameTree β → ℕ

/-- **A strategy that always names an actual child.** A strategy is legal when, for every history
and every nonempty list of children, the index it names at that node is inside the list. Nothing is
asked at leaves or at empty nodes, where there's no move to name. -/
def LegalStrategy (σ : Strategy β) : Prop :=
  ∀ h ts, ts ≠ [] → σ h (.node ts) < ts.length

/-- **A complete play of a tree by two strategies.** `Play σ τ p h t moves v` records the play that
starts at $t$ with player $p$ to move and history $h$, where the maximizer follows $\sigma$, the
minimizer follows $\tau$, histories grow by the move just played, and the play ends at a leaf
carrying $v$ after the moves in `moves`. The relation records the moves as well as the value,
because a principal variation is a sequence of moves and not only its payoff. An illegal choice
simply has no play through it, which is why existence asks for legality while the guarantees, given
a play, don't need to. -/
inductive Play (σ τ : Strategy β) : Bool → List ℕ → GameTree β → List ℕ → β → Prop
  | leaf (p : Bool) (h : List ℕ) (x : β) : Play σ τ p h (.leaf x) [] x
  | maxNode {h : List ℕ} {ts : List (GameTree β)} {t : GameTree β}
      {moves : List ℕ} {v : β}
      (hchild : ts[σ h (.node ts)]? = some t)
      (hplay : Play σ τ false (h ++ [σ h (.node ts)]) t moves v) :
      Play σ τ true h (.node ts) (σ h (.node ts) :: moves) v
  | minNode {h : List ℕ} {ts : List (GameTree β)} {t : GameTree β}
      {moves : List ℕ} {v : β}
      (hchild : ts[τ h (.node ts)]? = some t)
      (hplay : Play σ τ true (h ++ [τ h (.node ts)]) t moves v) :
      Play σ τ false h (.node ts) (τ h (.node ts) :: moves) v

/-- **Every play follows a path to its leaf.** If `Play σ τ p h t moves v` holds for strategies
$\sigma$ and $\tau$, either player $p$, and any history, tree, moves, and value, then `PathToLeaf t
moves v` holds. -/
theorem Play.pathToLeaf {σ τ : Strategy β} {p : Bool} {h : List ℕ}
    {t : GameTree β} {moves : List ℕ} {v : β} (hplay : Play σ τ p h t moves v) :
    PathToLeaf t moves v := by
  induction hplay with
  | leaf p h x => exact .leaf x
  | maxNode hchild _ ih => exact .cons hchild ih
  | minNode hchild _ ih => exact .cons hchild ih

/-- **The strategy the fail-soft search extracts.** For a player $p$, `optimalStrategy p` ignores
the history and plays the index `bestMove p` returns at the tree in front of it, with $0$ as the
totalizing answer at leaves and empty nodes, where no play passes anyway. The name is earned below
rather than assumed: the maximizer's version guarantees at least the minimax value against every
opponent, and the minimizer's guarantees at most that value. -/
def optimalStrategy (p : Bool) : Strategy α :=
  fun _ t => ((bestMove p t).ret.map Prod.fst).getD 0

/-- **The extracted strategies are legal.** For either player $p$, `optimalStrategy p` names an
actual child at every nonempty node, over any bounded linear order and whatever the history says. -/
theorem optimalStrategy_legal (p : Bool) : LegalStrategy (optimalStrategy (α := α) p) := by
  intro h ts hts
  obtain ⟨i, m, hr, hspec⟩ := exists_bestMoveList (p := p) hts
  have hi : i < ts.length := by
    cases p
    · obtain ⟨t, ht, -, -, -, -⟩ := hspec
      exact (List.getElem?_eq_some_iff.mp ht).1
    · obtain ⟨t, ht, -, -, -, -⟩ := hspec
      exact (List.getElem?_eq_some_iff.mp ht).1
  simpa [optimalStrategy, bestMove, hr] using hi

/-- **The maximizer's strategy moves to a child worth the node's value.** If the child
`optimalStrategy true` names at a node with children `ts`, under some history, is $t$, then the
minimax value of $t$ with the minimizer to move equals `minimaxList true ts`. -/
theorem optimalStrategy_true_spec {h : List ℕ} {ts : List (GameTree α)} {t : GameTree α}
    (hchild : ts[optimalStrategy true h (.node ts)]? = some t) :
    minimax false t = minimaxList true ts := by
  have hts : ts ≠ [] := fun hempty => by simp [hempty] at hchild
  obtain ⟨i, m, hr, u, hu, -, huval, -, -⟩ := exists_bestMoveList (p := true) hts
  simp only [optimalStrategy, bestMove, hr, Option.map_some, Option.getD_some] at hchild
  rw [hu] at hchild
  simp only [Option.some.injEq] at hchild
  exact hchild ▸ huval

/-- **The minimizer's strategy moves to a child worth the node's value.** If the child
`optimalStrategy false` names at a node with children `ts`, under some history, is $t$, then the
minimax value of $t$ with the maximizer to move equals `minimaxList false ts`. -/
theorem optimalStrategy_false_spec {h : List ℕ} {ts : List (GameTree α)} {t : GameTree α}
    (hchild : ts[optimalStrategy false h (.node ts)]? = some t) :
    minimax true t = minimaxList false ts := by
  have hts : ts ≠ [] := fun hempty => by simp [hempty] at hchild
  obtain ⟨i, m, hr, u, hu, -, huval, -, -⟩ := exists_bestMoveList (p := false) hts
  simp only [optimalStrategy, bestMove, hr, Option.map_some, Option.getD_some] at hchild
  rw [hu] at hchild
  simp only [Option.some.injEq] at hchild
  exact hchild ▸ huval

/-- **The maximizer's extracted strategy guarantees at least the minimax value.** Let $t$ be a game
tree over a bounded linear order, $p$ either player to move, and $\tau$ any minimizing strategy at
all, legal or not and history-dependent if it likes. Every complete play of $t$ in which the
maximizer follows `optimalStrategy true` ends at a leaf worth at least `minimax p t`. Covering
either player to move is what makes the induction go through: at a minimizing node the opponent
picks some child, whose value can't be below the minimum it was choosing from, and the guarantee
takes over again from there. -/
theorem minimax_le_play_optimalStrategy_true {τ : Strategy α} {p : Bool}
    {h : List ℕ} {t : GameTree α} {moves : List ℕ} {v : α}
    (hplay : Play (optimalStrategy true) τ p h t moves v) : minimax p t ≤ v := by
  induction hplay with
  | leaf p h x => simp [minimax]
  | maxNode hchild _ ih =>
      simp only [minimax]
      rw [← optimalStrategy_true_spec hchild]
      exact ih
  | minNode hchild _ ih =>
      simp only [minimax]
      exact (le_minimaxList_false_iff.1 le_rfl _ (List.mem_of_getElem? hchild)).trans ih

/-- **The minimizer's extracted strategy guarantees at most the minimax value.** Dually, every
complete play of a game tree $t$ over a bounded linear order, with either player $p$ to move and any
maximizing strategy, in which the minimizer follows `optimalStrategy false`, ends at a leaf worth at
most `minimax p t`. Together the two guarantees say the minimax value isn't just a number an
evaluation function produces, since each side can enforce its half of it. -/
theorem play_le_minimax_optimalStrategy_false {σ : Strategy α} {p : Bool}
    {h : List ℕ} {t : GameTree α} {moves : List ℕ} {v : α}
    (hplay : Play σ (optimalStrategy false) p h t moves v) : v ≤ minimax p t := by
  induction hplay with
  | leaf p h x => simp [minimax]
  | maxNode hchild _ ih =>
      simp only [minimax]
      exact ih.trans (minimaxList_true_le_iff.1 le_rfl _ (List.mem_of_getElem? hchild))
  | minNode hchild _ ih =>
      simp only [minimax]
      rw [← optimalStrategy_false_spec hchild]
      exact ih

/-- **The height of a game tree.** A leaf has height $0$, and an inner node has height one more than
the greatest height among its children, or $1$ when it has none. Values need no structure for this.
The height is here as fuel: a function that follows a child chosen by index can't see structurally
that the subtree is smaller. -/
def GameTree.height : GameTree β → ℕ
  | .leaf _ => 0
  | .node ts => 1 + List.foldr max 0 (ts.map GameTree.height)

private theorem le_foldr_max_of_mem {x : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    x ≤ List.foldr max 0 xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- **A child is shorter than its node.** For every game tree $t$ in a list `ts`, the height of $t$
is strictly below the height of the node with children `ts`. -/
theorem GameTree.height_child_lt {t : GameTree β} {ts : List (GameTree β)}
    (h : t ∈ ts) : GameTree.height t < GameTree.height (.node ts) := by
  have hle : GameTree.height t ≤ List.foldr max 0 (ts.map GameTree.height) :=
    le_foldr_max_of_mem (List.mem_map.mpr ⟨t, h, rfl⟩)
  have heq : GameTree.height (GameTree.node ts) =
      1 + List.foldr max 0 (ts.map GameTree.height) := by simp [GameTree.height]
  omega

/-- **The moves two strategies make, by recursion on fuel.** Given strategies for the maximizer and
the minimizer, fuel, the player to move, a history, and a tree, this follows the named child at each
node and records the indices. Exhausted fuel or a named index that isn't a child truncates the
sequence; `exists_play_playMovesFuel` says neither happens with legal strategies, a tree with no
empty nodes, and fuel past the height. -/
def playMovesFuel (σ τ : Strategy β) :
    ℕ → Bool → List ℕ → GameTree β → List ℕ
  | 0, _, _, _ => []
  | _ + 1, _, _, .leaf _ => []
  | n + 1, true, h, .node ts =>
      match ts[σ h (.node ts)]? with
      | some t => σ h (.node ts) :: playMovesFuel σ τ n false (h ++ [σ h (.node ts)]) t
      | none => []
  | n + 1, false, h, .node ts =>
      match ts[τ h (.node ts)]? with
      | some t => τ h (.node ts) :: playMovesFuel σ τ n true (h ++ [τ h (.node ts)]) t
      | none => []

/-- **Enough fuel finishes the game.** Let $\sigma$ and $\tau$ be legal strategies, let $t$ be a
game tree with no empty inner nodes, and let the fuel $n$ exceed the height of $t$. Then for either
player to move and any history, `playMovesFuel σ τ n` gives the moves of a complete play of $t$, for
some leaf value. -/
theorem exists_play_playMovesFuel {σ τ : Strategy β} (hσ : LegalStrategy σ)
    (hτ : LegalStrategy τ) {n : ℕ} {p : Bool} {h : List ℕ} {t : GameTree β}
    (hheight : GameTree.height t < n) (ht : t.NoEmptyNodes) :
    ∃ v, Play σ τ p h t (playMovesFuel σ τ n p h t) v := by
  induction n generalizing p h t with
  | zero => omega
  | succ n ih =>
      cases t with
      | leaf x =>
          exact ⟨x, by cases p <;> simp only [playMovesFuel] <;> exact Play.leaf _ _ _⟩
      | node ts =>
          have ht' : ts ≠ [] ∧ GameTree.NoEmptyNodesList ts := ht
          have hchild : ∀ u ∈ ts, u.NoEmptyNodes :=
            GameTree.noEmptyNodesList_iff.mp ht'.2
          cases p with
          | true =>
              have hi := hσ h ts ht'.1
              obtain ⟨u, hu⟩ : ∃ u, ts[σ h (.node ts)]? = some u :=
                ⟨ts[σ h (.node ts)], by simp [hi]⟩
              have hmem := List.mem_of_getElem? hu
              have hlt : GameTree.height u < n := by
                have := GameTree.height_child_lt hmem
                omega
              obtain ⟨v, hplay⟩ := ih hlt (hchild u hmem)
              exact ⟨v, by simp only [playMovesFuel, hu]; exact Play.maxNode hu hplay⟩
          | false =>
              have hi := hτ h ts ht'.1
              obtain ⟨u, hu⟩ : ∃ u, ts[τ h (.node ts)]? = some u :=
                ⟨ts[τ h (.node ts)], by simp [hi]⟩
              have hmem := List.mem_of_getElem? hu
              have hlt : GameTree.height u < n := by
                have := GameTree.height_child_lt hmem
                omega
              obtain ⟨v, hplay⟩ := ih hlt (hchild u hmem)
              exact ⟨v, by simp only [playMovesFuel, hu]; exact Play.minNode hu hplay⟩

/-- **Legal strategies always finish a tree whose nodes have children.** For legal strategies
$\sigma$ and $\tau$, either player to move, any history, and a game tree with no empty inner nodes,
there are moves and a leaf value forming a complete play. The invariant matters here and nowhere in
the one-sided guarantees, which are conditional on a play that's already in hand. -/
theorem exists_play {σ τ : Strategy β} (hσ : LegalStrategy σ) (hτ : LegalStrategy τ)
    (p : Bool) (h : List ℕ) {t : GameTree β} (ht : t.NoEmptyNodes) :
    ∃ moves v, Play σ τ p h t moves v := by
  obtain ⟨v, hplay⟩ := exists_play_playMovesFuel hσ hτ
    (n := GameTree.height t + 1) (by omega) ht
  exact ⟨_, v, hplay⟩

/-- **The maximizer's guarantee as a completed game.** Against any legal, history-dependent
minimizing strategy, with either player to move, play of a tree with no empty inner nodes in which
the maximizer follows `optimalStrategy true` reaches a leaf worth at least the minimax value, along
a genuine path to that leaf. -/
theorem optimalStrategy_true_guarantees {τ : Strategy α} (hτ : LegalStrategy τ)
    (p : Bool) {t : GameTree α} (ht : t.NoEmptyNodes) :
    ∃ moves v, Play (optimalStrategy true) τ p [] t moves v ∧
      PathToLeaf t moves v ∧ minimax p t ≤ v := by
  obtain ⟨moves, v, hplay⟩ := exists_play (optimalStrategy_legal true) hτ p [] ht
  exact ⟨moves, v, hplay, hplay.pathToLeaf, minimax_le_play_optimalStrategy_true hplay⟩

/-- **The minimizer's guarantee as a completed game.** Against any legal maximizing strategy, with
either player to move, play of a tree with no empty inner nodes in which the minimizer follows
`optimalStrategy false` reaches a leaf worth at most the minimax value. -/
theorem optimalStrategy_false_guarantees {σ : Strategy α} (hσ : LegalStrategy σ)
    (p : Bool) {t : GameTree α} (ht : t.NoEmptyNodes) :
    ∃ moves v, Play σ (optimalStrategy false) p [] t moves v ∧
      PathToLeaf t moves v ∧ v ≤ minimax p t := by
  obtain ⟨moves, v, hplay⟩ := exists_play hσ (optimalStrategy_legal false) p [] ht
  exact ⟨moves, v, hplay, hplay.pathToLeaf, play_le_minimax_optimalStrategy_false hplay⟩

/-- **The principal variation.** For a player $p$ to move, `principalVariation p t` is the sequence
of moves made when both sides follow their extracted optimal strategies from the root of $t$, taking
the earliest move whenever several are equally good. The tie rule is what makes this one definite
line rather than a choice among optimal lines, and the height of $t$ supplies the fuel, so the
definition computes. On a tree with an empty inner node the line can stop there, which is why the
specification asks for the invariant. -/
def principalVariation (p : Bool) (t : GameTree α) : List ℕ :=
  playMovesFuel (optimalStrategy true) (optimalStrategy false)
    (GameTree.height t + 1) p [] t

/-- **The principal variation reaches a leaf worth exactly the minimax value.** For either player
$p$ to move and a game tree $t$ with no empty inner nodes, `principalVariation p t` is the move
sequence of a complete play of $t$ by the two optimal strategies, it forms a path to the leaf
reached, and that leaf is worth `minimax p t`. Neither inequality is a separate argument: the
maximizer's guarantee gives one and the minimizer's gives the other, for the same completed play. -/
theorem principalVariation_spec (p : Bool) {t : GameTree α} (ht : t.NoEmptyNodes) :
    ∃ v, Play (optimalStrategy true) (optimalStrategy false) p [] t
        (principalVariation p t) v ∧
      PathToLeaf t (principalVariation p t) v ∧ v = minimax p t := by
  obtain ⟨v, hplay⟩ := exists_play_playMovesFuel (optimalStrategy_legal true)
    (optimalStrategy_legal false) (n := GameTree.height t + 1) (by omega) ht
  exact ⟨v, hplay, hplay.pathToLeaf,
    le_antisymm (play_le_minimax_optimalStrategy_false hplay)
      (minimax_le_play_optimalStrategy_true hplay)⟩

/-- **The principal variation is a path to a leaf carrying the minimax value.** This is
`principalVariation_spec` in the form a caller who doesn't care about the play relation usually
wants: for either player $p$ and a tree $t$ with no empty inner nodes, `PathToLeaf t
(principalVariation p t) (minimax p t)` holds. -/
theorem principalVariation_pathToLeaf (p : Bool) {t : GameTree α} (ht : t.NoEmptyNodes) :
    PathToLeaf t (principalVariation p t) (minimax p t) := by
  obtain ⟨v, -, hpath, hv⟩ := principalVariation_spec p ht
  exact hv ▸ hpath

/-! ## Determinacy -/

/-- **The maximizer can force the leaf to satisfy a predicate.** `MaxForces p t P σ` says $\sigma$
is legal and every complete play of $t$ from the empty history, with $p$ to move, the maximizer
following $\sigma$, and any minimizing strategy, ends at a leaf whose value satisfies $P$. Keeping
determinacy in terms of the play relation, rather than introducing a second recursion on trees, is
what prevents two slightly different notions of play from appearing. -/
def MaxForces (p : Bool) (t : GameTree β) (P : β → Prop) (σ : Strategy β) : Prop :=
  LegalStrategy σ ∧ ∀ τ moves x, Play σ τ p [] t moves x → P x

/-- **The minimizer can force the leaf to satisfy a predicate.** `MinForces p t Q τ` says $\tau$ is
legal and every complete play of $t$ from the empty history, with $p$ to move, the minimizer
following $\tau$, and any maximizing strategy, ends at a leaf whose value satisfies $Q$. -/
def MinForces (p : Bool) (t : GameTree β) (Q : β → Prop) (τ : Strategy β) : Prop :=
  LegalStrategy τ ∧ ∀ σ moves x, Play σ τ p [] t moves x → Q x

/-- **The extracted maximizing strategy forces at least the minimax value.** For either player $p$
to move and every game tree $t$ over a bounded linear order, `optimalStrategy true` satisfies
`MaxForces p t (fun x => minimax p t ≤ x)`. No invariant is needed, since the statement is about the
plays that exist. -/
theorem optimalStrategy_true_forces_minimax (p : Bool) (t : GameTree α) :
    MaxForces p t (fun x => minimax p t ≤ x) (optimalStrategy true) :=
  ⟨optimalStrategy_legal true, fun _ _ _ hplay =>
    minimax_le_play_optimalStrategy_true hplay⟩

/-- **The extracted minimizing strategy forces at most the minimax value.** For either player $p$ to
move and every game tree $t$ over a bounded linear order, `optimalStrategy false` satisfies
`MinForces p t (fun x => x ≤ minimax p t)`. -/
theorem optimalStrategy_false_forces_minimax (p : Bool) (t : GameTree α) :
    MinForces p t (fun x => x ≤ minimax p t) (optimalStrategy false) :=
  ⟨optimalStrategy_legal false, fun _ _ _ hplay =>
    play_le_minimax_optimalStrategy_false hplay⟩

/-- **Two enforced predicates have to overlap.** Let $t$ be a game tree with no empty inner nodes.
If a maximizing strategy forces $P$ and a minimizing strategy forces $Q$, with the same player to
move, then some value satisfies both, namely the leaf the two strategies reach against each other.
The invariant is exactly where empty nodes matter: legal strategies on an empty node vacuously
enforce anything, because there's no completed play whose leaf could disagree. -/
theorem exists_of_maxForces_of_minForces {p : Bool} {t : GameTree β} (ht : t.NoEmptyNodes)
    {P Q : β → Prop} {σ τ : Strategy β} (hσ : MaxForces p t P σ)
    (hτ : MinForces p t Q τ) : ∃ x, P x ∧ Q x := by
  obtain ⟨moves, x, hplay⟩ := exists_play hσ.1 hτ.1 p [] ht
  exact ⟨x, hσ.2 τ moves x hplay, hτ.2 σ moves x hplay⟩

/-- **The minimax value is the best threshold the maximizer can enforce.** For either player $p$, a
game tree $t$ with no empty inner nodes over a bounded linear order, and a threshold $c$, some
maximizing strategy forces a leaf worth at least $c$ exactly when $c$ is at most `minimax p t`. One
direction is the extracted strategy; the other plays an alleged better strategy against the
minimizer's extracted one, which is why determinacy here needs no further induction. -/
theorem exists_maxForces_ge_iff {p : Bool} {t : GameTree α} (ht : t.NoEmptyNodes) (c : α) :
    (∃ σ, MaxForces p t (fun x => c ≤ x) σ) ↔ c ≤ minimax p t := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, hcx, hx⟩ := exists_of_maxForces_of_minForces ht hσ
      (optimalStrategy_false_forces_minimax p t)
    exact hcx.trans hx
  · intro hc
    exact ⟨optimalStrategy true, optimalStrategy_legal true,
      fun τ moves x hplay => hc.trans (minimax_le_play_optimalStrategy_true hplay)⟩

/-- **The minimax value is the best threshold the minimizer can enforce.** Dually, for either player
$p$, a tree $t$ with no empty inner nodes, and a threshold $c$, some minimizing strategy forces a
leaf worth at most $c$ exactly when `minimax p t` is at most $c$. -/
theorem exists_minForces_le_iff {p : Bool} {t : GameTree α} (ht : t.NoEmptyNodes) (c : α) :
    (∃ τ, MinForces p t (fun x => x ≤ c) τ) ↔ minimax p t ≤ c := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨x, hx, hxc⟩ := exists_of_maxForces_of_minForces ht
      (optimalStrategy_true_forces_minimax p t) hτ
    exact hx.trans hxc
  · intro hc
    exact ⟨optimalStrategy false, optimalStrategy_legal false,
      fun σ moves x hplay => (play_le_minimax_optimalStrategy_false hplay).trans hc⟩

/-- **Strict thresholds for the maximizer.** For either player $p$, a tree $t$ with no empty inner
nodes, and a threshold $c$, some maximizing strategy forces a leaf worth strictly more than $c$
exactly when $c$ is strictly below `minimax p t`. -/
theorem exists_maxForces_gt_iff {p : Bool} {t : GameTree α} (ht : t.NoEmptyNodes) (c : α) :
    (∃ σ, MaxForces p t (fun x => c < x) σ) ↔ c < minimax p t := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, hcx, hx⟩ := exists_of_maxForces_of_minForces ht hσ
      (optimalStrategy_false_forces_minimax p t)
    exact hcx.trans_le hx
  · intro hc
    exact ⟨optimalStrategy true, optimalStrategy_legal true,
      fun τ moves x hplay => hc.trans_le (minimax_le_play_optimalStrategy_true hplay)⟩

/-- **Strict thresholds for the minimizer.** For either player $p$, a tree $t$ with no empty inner
nodes, and a threshold $c$, some minimizing strategy forces a leaf worth strictly less than $c$
exactly when `minimax p t` is strictly below $c$. -/
theorem exists_minForces_lt_iff {p : Bool} {t : GameTree α} (ht : t.NoEmptyNodes) (c : α) :
    (∃ τ, MinForces p t (fun x => x < c) τ) ↔ minimax p t < c := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨x, hx, hxc⟩ := exists_of_maxForces_of_minForces ht
      (optimalStrategy_true_forces_minimax p t) hτ
    exact hx.trans_lt hxc
  · intro hc
    exact ⟨optimalStrategy false, optimalStrategy_legal false,
      fun σ moves x hplay => (play_le_minimax_optimalStrategy_false hplay).trans_lt hc⟩

/-- **Threshold determinacy for a finite perfect-information tree.** Let $t$ have no empty inner
nodes and let $c$ be any threshold. With either player to move, either the maximizer can ensure at
least $c$ or the minimizer can ensure strictly less than $c$, and the two can't both happen. The
player to move is part of the statement, so this covers the maximizer moving first and the minimizer
moving first alike. -/
theorem finite_threshold_determinacy {p : Bool} {t : GameTree α} (ht : t.NoEmptyNodes)
    (c : α) :
    ((∃ σ, MaxForces p t (fun x => c ≤ x) σ) ∨
      (∃ τ, MinForces p t (fun x => x < c) τ)) ∧
    ¬((∃ σ, MaxForces p t (fun x => c ≤ x) σ) ∧
      (∃ τ, MinForces p t (fun x => x < c) τ)) := by
  rw [exists_maxForces_ge_iff ht, exists_minForces_lt_iff ht]
  constructor
  · by_cases h : c ≤ minimax p t
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge h)
  · rintro ⟨h₁, h₂⟩
    exact absurd (h₁.trans_lt h₂) (lt_irrefl c)

/-! ### Wins, draws, and losses -/

/-- **The three outcomes of a win, loss, and draw game.** The outcomes are `Fin 3`, ordered from the
minimizer's win through the draw to the maximizer's win, so the bounded linear order structure comes
with the type. A type with exactly these outcomes says what a choice of numbers plus a hypothesis
that every leaf is one of them would have to repeat at every use. -/
abbrev GameOutcome := Fin 3

namespace GameOutcome

/-- A win for the minimizer, the least outcome. -/
def minWin : GameOutcome := 0

/-- A draw, the middle outcome. -/
def draw : GameOutcome := 1

/-- A win for the maximizer, the greatest outcome. -/
def maxWin : GameOutcome := 2

/-- The minimizer's win sits below the draw. -/
theorem minWin_lt_draw : minWin < draw := by decide

/-- The draw sits below the maximizer's win. -/
theorem draw_lt_maxWin : draw < maxWin := by decide

/-- **Every outcome is one of the three.** Any `GameOutcome` is the minimizer's win, the draw, or
the maximizer's win. -/
theorem eq_minWin_or_eq_draw_or_eq_maxWin (x : GameOutcome) :
    x = minWin ∨ x = draw ∨ x = maxWin := by
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
    have := x.isLt
    omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- The minimizer's win is the bottom of the outcome order. -/
@[simp] theorem minWin_eq_bot : minWin = ⊥ := by decide

/-- The maximizer's win is the top of the outcome order. -/
@[simp] theorem maxWin_eq_top : maxWin = ⊤ := by decide

end GameOutcome

/-- **A winning strategy for the maximizer.** `MaxWinningStrategy p t σ` says $\sigma$ forces the
maximizer's win in the outcome tree $t$, with $p$ to move, against every minimizing strategy. -/
def MaxWinningStrategy (p : Bool) (t : GameTree GameOutcome)
    (σ : Strategy GameOutcome) : Prop :=
  MaxForces p t (fun x => x = GameOutcome.maxWin) σ

/-- **A winning strategy for the minimizer.** `MinWinningStrategy p t τ` says $\tau$ forces the
minimizer's win in the outcome tree $t$, with $p$ to move, against every maximizing strategy. -/
def MinWinningStrategy (p : Bool) (t : GameTree GameOutcome)
    (τ : Strategy GameOutcome) : Prop :=
  MinForces p t (fun x => x = GameOutcome.minWin) τ

/-- **The maximizer can force a win exactly when the tree is worth a win.** For either player $p$ to
move and an outcome tree $t$ with no empty inner nodes, some maximizing strategy wins exactly when
`minimax p t` is `GameOutcome.maxWin`, and the extracted strategy is a witness when one exists. -/
theorem exists_maxWinningStrategy_iff {p : Bool} {t : GameTree GameOutcome}
    (ht : t.NoEmptyNodes) :
    (∃ σ, MaxWinningStrategy p t σ) ↔ minimax p t = GameOutcome.maxWin := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (exists_maxForces_ge_iff ht GameOutcome.maxWin).mp
      ⟨σ, hσ.1, fun τ moves x hplay => le_of_eq (hσ.2 τ moves x hplay).symm⟩
    exact le_antisymm (GameOutcome.maxWin_eq_top ▸ le_top) h
  · intro h
    refine ⟨optimalStrategy true, optimalStrategy_legal true, ?_⟩
    intro τ moves x hplay
    have hx := minimax_le_play_optimalStrategy_true hplay
    rw [h] at hx
    exact le_antisymm (GameOutcome.maxWin_eq_top ▸ le_top) hx

/-- **The minimizer can force a win exactly when the tree is worth its win.** For either player $p$
to move and an outcome tree $t$ with no empty inner nodes, some minimizing strategy wins exactly
when `minimax p t` is `GameOutcome.minWin`. -/
theorem exists_minWinningStrategy_iff {p : Bool} {t : GameTree GameOutcome}
    (ht : t.NoEmptyNodes) :
    (∃ τ, MinWinningStrategy p t τ) ↔ minimax p t = GameOutcome.minWin := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h := (exists_minForces_le_iff ht GameOutcome.minWin).mp
      ⟨τ, hτ.1, fun σ moves x hplay => le_of_eq (hτ.2 σ moves x hplay)⟩
    exact le_antisymm h (GameOutcome.minWin_eq_bot ▸ bot_le)
  · intro h
    refine ⟨optimalStrategy false, optimalStrategy_legal false, ?_⟩
    intro σ moves x hplay
    have hx := play_le_minimax_optimalStrategy_false hplay
    rw [h] at hx
    exact le_antisymm hx (GameOutcome.minWin_eq_bot ▸ bot_le)

/-- **Zermelo's theorem for finite win, loss, and draw trees.** Let $t$ be a game tree whose leaves
carry outcomes, with no empty inner nodes, and let $p$ be either player to move. Exactly one of
three situations holds, and `minimax p t` says which. The tree may be worth the maximizer's win, in
which case the maximizer has a winning strategy and the minimizer can't even ensure a draw or better
for itself; it may dually be worth the minimizer's win; or it may be worth the draw.

The middle case is stated without blurring "force a draw" into something false. There the maximizer
has a strategy ensuring a draw or better, the minimizer has a strategy ensuring a draw or better
from the other side, and neither player has a winning strategy. The one-sided guarantees don't say
that either strategy forces an exact draw against every opponent; `principalVariation_draw`
supplies the exact draw when both sides play optimally at once. The statement doesn't assume the
maximizer moves first, since $p$ is whoever moves first. The proof supplies the extracted fail-soft
strategies rather than a separate backward induction. Derived here from the threshold
characterizations. -/
theorem zermelo {p : Bool} {t : GameTree GameOutcome} (ht : t.NoEmptyNodes) :
    (minimax p t = GameOutcome.maxWin ∧
        (∃ σ, MaxWinningStrategy p t σ) ∧
        ¬∃ τ, MinForces p t (fun x => x ≤ GameOutcome.draw) τ) ∨
    (minimax p t = GameOutcome.draw ∧
        (∃ σ, MaxForces p t (fun x => GameOutcome.draw ≤ x) σ) ∧
        (∃ τ, MinForces p t (fun x => x ≤ GameOutcome.draw) τ) ∧
        (¬∃ σ, MaxWinningStrategy p t σ) ∧
        (¬∃ τ, MinWinningStrategy p t τ)) ∨
    (minimax p t = GameOutcome.minWin ∧
        (∃ τ, MinWinningStrategy p t τ) ∧
        ¬∃ σ, MaxForces p t (fun x => GameOutcome.draw ≤ x) σ) := by
  rcases GameOutcome.eq_minWin_or_eq_draw_or_eq_maxWin (minimax p t) with h | h | h
  · right; right
    refine ⟨h, (exists_minWinningStrategy_iff ht).mpr h, ?_⟩
    rw [exists_maxForces_ge_iff ht, h]
    decide
  · right; left
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · rw [exists_maxForces_ge_iff ht, h]
    · rw [exists_minForces_le_iff ht, h]
    · rw [exists_maxWinningStrategy_iff ht, h]
      decide
    · rw [exists_minWinningStrategy_iff ht, h]
      decide
  · left
    refine ⟨h, (exists_maxWinningStrategy_iff ht).mpr h, ?_⟩
    rw [exists_minForces_le_iff ht, h]
    decide

/-- **In the drawn case, optimal play by both sides really draws.** If an outcome tree $t$ with no
empty inner nodes is worth the draw, with either player $p$ to move, then `principalVariation p t`
is a path to a drawn leaf. This is the exact-play companion to the two one-sided guarantees in
`zermelo`. -/
theorem principalVariation_draw {p : Bool} {t : GameTree GameOutcome}
    (ht : t.NoEmptyNodes) (h : minimax p t = GameOutcome.draw) :
    PathToLeaf t (principalVariation p t) GameOutcome.draw := by
  have hpath := principalVariation_pathToLeaf p ht
  rwa [h] at hpath

end Cslib.Algorithms.Lean.AlphaBeta
