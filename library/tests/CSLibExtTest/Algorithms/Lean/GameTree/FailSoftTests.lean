/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public meta import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import Mathlib.Order.Fin.Basic
public meta import Mathlib.Order.Fin.Basic

/-!
# Fail-soft alpha-beta tests

Executed fixtures, with values in `Fin 101` (`⊥ = 0`, `⊤ = 100`), following
`AlphaBetaTests`. For every window `[a, b]` with `a < b` drawn from a grid, each run checks
Fishburn's relation for the fail-soft result against the minimax value, for the fail-hard result
against the fail-soft one, and for the fail-hard result against the minimax value. It also checks
that the two searches evaluate the same number of leaves, that neither evaluates more leaves than
the tree has, and that a single-point window at the minimax value is exact. A second routine
compares nested windows, where narrowing may lose precision and mustn't cost leaves.

The fixtures include the cases where fail-soft search is strictly sharper: a node without moves,
where it returns `⊥` or `⊤` instead of an end of the window, and children that all land outside
the window. A crossed window pins the boundary of the cost equality, which needs `a < b`. Closed
checks instantiate the theorems.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def lf (x : ℕ) : GameTree V := .leaf (Fin.ofNat 101 x)

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- Run every single-window check on one tree, and return how many windows made the fail-soft
result differ from the fail-hard one, so a caller can see the improvement isn't vacuous. -/
private meta def check (label : String) (p : Bool) (t : GameTree V) (quiet : Bool := false) :
    IO ℕ := do
  let m := minimax p t
  let mut sharper := 0
  unless (alphaBetaSoft p ⊥ ⊤ t).ret == m && (alphaBetaSoft p m m t).ret == m do
    throw (IO.userError s!"{label}: full or single-point window isn't exact, minimax {m}")
  for a in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
    for b in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
      if a < b then
        let a' := val a
        let b' := val b
        let s := alphaBetaSoft p a' b' t
        let h := alphaBeta p a' b' t
        unless decide (Fishburn a' b' m s.ret) && decide (Fishburn a' b' s.ret h.ret) &&
            decide (Fishburn a' b' m h.ret) do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: soft {s.ret}, hard {h.ret}, minimax {m}")
        unless s.time == h.time && s.time ≤ leaves t do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: soft {s.time} leaves, hard {h.time}, \
              tree has {leaves t}")
        if s.ret != h.ret then
          sharper := sharper + 1
  unless quiet do
    IO.println s!"{label}: minimax {m}, fail-soft sharper on {sharper} windows, \
      {(alphaBetaSoft p ⊥ ⊤ t).time} of {leaves t} leaves with the full window"
  return sharper

/-- Compare every pair of nested windows from a coarser grid. Narrowing has to keep Fishburn's
relation against the wide-window result, and it mustn't evaluate more leaves. -/
private meta def checkWindows (label : String) (p : Bool) (t : GameTree V) : IO Unit := do
  for a in [0, 25, 50, 75, 100] do
    for b in [0, 25, 50, 75, 100] do
      for a' in [0, 25, 50, 75, 100] do
        for b' in [0, 25, 50, 75, 100] do
          if a < b && a' ≤ a && b ≤ b' then
            let n := alphaBetaSoft p (val a) (val b) t
            let w := alphaBetaSoft p (val a') (val b') t
            unless decide (Fishburn (val a) (val b) w.ret n.ret) && n.time ≤ w.time do
              throw (IO.userError
                s!"{label}: [{a}, {b}] inside [{a'}, {b'}]: narrow {n.ret} \
                  ({n.time} leaves), wide {w.ret} ({w.time} leaves)")

/-- One concrete run, checked against both searches and against the minimax value. -/
private meta def expect (label : String) (p : Bool) (a b : ℕ) (t : GameTree V)
    (soft hard : ℕ) : IO Unit := do
  let s := (alphaBetaSoft p (val a) (val b) t).ret
  let h := (alphaBeta p (val a) (val b) t).ret
  unless s == val soft && h == val hard do
    throw (IO.userError s!"{label}: soft {s} (wanted {soft}), hard {h} (wanted {hard})")
  IO.println s!"{label}: window [{a}, {b}], soft {s}, hard {h}, minimax {minimax p t}"

-- Nipkow's example, moved away from the ends of `Fin 101`: an empty node is worth `⊥` to the
-- maximizer, fail-soft search says so, and fail-hard search can only report the lower end.
#eval expect "no moves (maximizer)" true 10 20 (.node []) 0 10
#eval expect "no moves (minimizer)" false 10 20 (.node []) 100 20
#eval expect "one empty child" true 10 20 (.node [.node []]) 100 20
#eval expect "every child below the window" true 10 20 (.node [lf 3, lf 7, lf 5]) 7 10
#eval expect "every child above the window" false 80 90 (.node [lf 97, lf 93, lf 95]) 93 90

-- A crossed window is where the cost equality stops. The fail-hard scan sees `b ≤ a` and stops
-- after its first child, while the fail-soft accumulator starts at `⊥` and scans both.
#eval do
  let t : GameTree V := .node [lf 0, lf 0]
  let s := alphaBetaSoft true (val 10) (val 5) t
  let h := alphaBeta true (val 10) (val 5) t
  unless s.time == 2 && h.time == 1 && s.time ≤ leaves t do
    throw (IO.userError s!"crossed window: soft {s.time} leaves, hard {h.time}")
  IO.println s!"crossed window [10, 5]: soft {s.time} leaves, hard {h.time}"

-- The accumulator on its own: an exhausted scan returns it, and one already past the window
-- stops after the first child.
#eval do
  unless (alphaBetaSoftList true (val 10) (val 20) (val 7) []).ret == val 7 &&
      (alphaBetaSoftList true (val 10) (val 20) (val 30) [lf 1, lf 2]).time == 1 &&
      (alphaBetaSoftList false (val 10) (val 20) (val 3) [lf 90, lf 91]).time == 1 do
    throw (IO.userError "accumulator fixtures")
  IO.println "accumulator: empty scan returns it, one past the window stops at once"

#eval do
  let fixtures : List (String × Bool × GameTree V) :=
    [("R&N Figure 5.5", true,
        .node [.node [lf 3, lf 12, lf 8], .node [lf 2, lf 4, lf 6], .node [lf 14, lf 5, lf 2]]),
      ("no moves (maximizer)", true, .node []),
      ("no moves (minimizer)", false, .node []),
      ("empty children", true, .node [.node [], lf 42, .node [.node []]]),
      ("chain of single moves", true, .node [.node [.node [.node [lf 42]]]]),
      ("deep cutoff", true, .node [.node [.node [lf 5, lf 6], .node [lf 7, lf 4, lf 5]],
        .node [.node [lf 3]], .node [.node [lf 6], .node [lf 6, lf 9]]]),
      ("ties everywhere", false, .node [.node [lf 50, lf 50], .node [lf 50, lf 50]])]
  for (label, p, t) in fixtures do
    let _ ← check label p t
    checkWindows label p t

/-- A pseudo-random tree from seed `s`, branching 0 to 3 and depth at most `d`. Empty inner
nodes occur, since they're where the two searches differ most. -/
private meta def rand (s : ℕ) : ℕ → ℕ × GameTree V
  | 0 => ((s * 1103515245 + 12345) % 2147483648, lf (s % 101))
  | d + 1 =>
    let s := (s * 1103515245 + 12345) % 2147483648
    if s % 6 == 0 then (s, lf (s / 7 % 101)) else
    let k := s / 11 % 4
    let (s, ts) := (List.range k).foldl (fun (acc : ℕ × List (GameTree V)) _ =>
      let (s', t) := rand acc.1 d
      (s', acc.2 ++ [t])) (s, [])
    (s, .node ts)

#eval do
  let mut sharper := 0
  for i in [0:300] do
    let (_, t) := rand (i * 7919 + 1) 5
    sharper := sharper + (← check s!"random {i}" (i % 2 == 0) t (quiet := true))
    if i < 40 then
      checkWindows s!"random {i}" (i % 2 == 0) t
  unless 0 < sharper do
    throw (IO.userError "fail-soft was never sharper, so the fixtures aren't exercising it")
  IO.println s!"300 pseudo-random trees: Fishburn on every window, equal leaf counts, \
    fail-soft sharper on {sharper} tree-window pairs; nested windows on the first 40"

/-! Closed checks -/

example (p : Bool) (t : GameTree V) : (alphaBetaSoft p ⊥ ⊤ t).ret = minimax p t :=
  alphaBetaSoft_bot_top p t

example (p : Bool) {a b : V} (t : GameTree V) (h : a < b) :
    Fishburn a b (minimax p t) (alphaBetaSoft p a b t).ret :=
  alphaBetaSoft_fishburn p t h

example (p : Bool) {a b : V} (t : GameTree V) (h : a < b) :
    Fishburn a b (alphaBetaSoft p a b t).ret (alphaBeta p a b t).ret ∧
      Fishburn a b (minimax p t) (alphaBeta p a b t).ret ∧
      (alphaBetaSoft p a b t).time = (alphaBeta p a b t).time :=
  ⟨alphaBeta_fishburn_alphaBetaSoft p t h, alphaBeta_fishburn p t h,
    alphaBetaSoft_time_eq_alphaBeta p t h⟩

example (p : Bool) {a b a' b' : V} (t : GameTree V) (h : a < b) (ha : a' ≤ a) (hb : b ≤ b') :
    Fishburn a b (alphaBetaSoft p a' b' t).ret (alphaBetaSoft p a b t).ret ∧
      (alphaBetaSoft p a b t).time ≤ (alphaBetaSoft p a' b' t).time :=
  ⟨alphaBetaSoft_fishburn_windows p t h ha hb,
    alphaBetaSoft_time_le_time_of_windows p t h ha hb⟩

example {p : Bool} {a b : V} {t : GameTree V} (ha : a ≤ minimax p t)
    (hb : minimax p t ≤ b) : (alphaBetaSoft p a b t).ret = minimax p t :=
  alphaBetaSoft_exact ha hb

/-- Stored bounds may narrow the window: the search still answers the caller's window, which is
the step a transposition table takes on a hit that doesn't settle the call outright. -/
example (p : Bool) {a b lo hi : V} (t : GameTree V) (hlo : lo ≤ minimax p t)
    (hhi : minimax p t ≤ hi) (h : max a lo < min b hi) :
    Fishburn a b (minimax p t) (alphaBetaSoft p (max a lo) (min b hi) t).ret :=
  Fishburn.of_narrowed hlo hhi (alphaBetaSoft_fishburn p t h)

/-- A fail-soft result outside its window is a bound a caller can keep. -/
example (p : Bool) {a b : V} (t : GameTree V) (h : a < b) :
    (a < (alphaBetaSoft p a b t).ret → (alphaBetaSoft p a b t).ret ≤ minimax p t) ∧
      ((alphaBetaSoft p a b t).ret < b → minimax p t ≤ (alphaBetaSoft p a b t).ret) :=
  ⟨(alphaBetaSoft_fishburn p t h).le_value, (alphaBetaSoft_fishburn p t h).value_le⟩

example (p : Bool) (a b : V) (t : GameTree V) : (alphaBetaSoft p a b t).time ≤ leaves t :=
  alphaBetaSoft_time_le p a b t

#print axioms alphaBetaSoft_fishburn
#print axioms alphaBetaSoft_exact
#print axioms alphaBeta_fishburn_alphaBetaSoft
#print axioms alphaBeta_fishburn
#print axioms alphaBetaSoft_time_eq_alphaBeta
#print axioms alphaBetaSoft_fishburn_windows
#print axioms alphaBetaSoft_time_le_time_of_windows
#print axioms Fishburn.of_narrowed

end Cslib.Algorithms.Lean.AlphaBeta
