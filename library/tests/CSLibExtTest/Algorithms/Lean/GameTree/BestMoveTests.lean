/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.BestMove
public meta import CSLibExt.Algorithms.Lean.GameTree.BestMove

/-!
# Best-move, strategy, and Zermelo tests

Executed fixtures, with values in `Fin 101` (`⊥ = 0`, `⊤ = 100`), following `FailSoftTests`. The
general-window routine checks the best-move scan against the exact minimax value of every child and
against the fail-soft list search itself, for every window in a grid and for both players. That
brute-force comparison is the point: the tests can see the unexamined suffix the scan couldn't, so
they check the honest cutoff specification rather than a global claim the scan hasn't earned, and
they count the windows where that suffix really does contain a better move. The full-window routine
checks the first optimal index, the exact score, and the leaf count of the underlying search, while
the play routine follows principal variations and optimal strategies against history-dependent
opponents to actual leaves.

Concrete fixtures pin the boundaries: a cutoff whose suffix is better, a scan with no improving
move where the fail-soft accumulator is still sharper, ties at `⊥` and `⊤`, empty nodes, the
degenerate order, and drawn and decided outcome trees with either player to move. Closed checks
instantiate the theorems.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def lf (x : ℕ) : GameTree V := .leaf (Fin.ofNat 101 x)

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- The exact value of each child, with the other player to move. -/
private meta def childValues (p : Bool) (ts : List (GameTree V)) : List V :=
  ts.map fun t => minimax (!p) t

/-- Follow child indices to a leaf, if they really lead to one. -/
private meta def follow {β : Type} : GameTree β → List ℕ → Option β
  | .leaf x, [] => some x
  | .node ts, i :: moves => ts[i]?.bind fun t => follow t moves
  | _, _ => none

/-- Check one list of children in every window from a grid, for both players. Returns how many
windows cut off with a strictly better move still sitting in the unexamined suffix, so a caller can
see the honest specification being exercised rather than merely stated. -/
private meta def checkScan (label : String) (ts : List (GameTree V)) : IO ℕ := do
  let mut betterSuffix := 0
  for p in [true, false] do
    let vals := childValues p ts
    for a in [0, 10, 25, 40, 50, 60, 75, 90] do
      for b in [10, 25, 40, 50, 60, 75, 90, 100] do
        if a < b then
          let a' := val a
          let b' := val b
          let scan := alphaBetaSoftBestMoveList p a' b' ts
          let soft := alphaBetaSoftList p a' b' (if p then ⊥ else ⊤) ts
          let seen := alphaBetaSoftBestMoveListExamined p a' b' ts
          let where_ := s!"{label}, player {p}, window [{a}, {b}]"
          unless scan.time == soft.time && seen ≤ ts.length do
            throw (IO.userError
              s!"{where_}: scan {scan.time} leaves and {seen} children, \
                fail-soft {soft.time} leaves")
          match scan.ret with
          | none =>
              unless seen == ts.length &&
                  vals.all (fun v => if p then v ≤ a' else b' ≤ v) do
                throw (IO.userError s!"{where_}: no move, child values {vals}")
          | some (i, m) =>
              let some kept := vals[i]? |
                throw (IO.userError s!"{where_}: index {i} isn't a child of {vals}")
              let before := vals.take i
              let examined := vals.take seen
              let cutoff := if p then b' ≤ m else m ≤ a'
              unless scan.ret.map Prod.snd == some soft.ret && i < seen &&
                  (if p then a' < m && m ≤ kept && before.all (· < m) &&
                      examined.all (· ≤ kept)
                   else m < b' && kept ≤ m && before.all (m < ·) &&
                      examined.all (kept ≤ ·)) do
                throw (IO.userError
                  s!"{where_}: kept {(i, m)} of {vals}, examined {seen}, \
                    fail-soft {soft.ret}")
              if cutoff then
                unless seen == i + 1 do
                  throw (IO.userError s!"{where_}: cutoff at {i} examined {seen}")
                if (vals.drop seen).any (fun v => if p then kept < v else v < kept) then
                  betterSuffix := betterSuffix + 1
              else
                unless seen == ts.length && m == kept &&
                    vals.all (fun v => if p then v ≤ m else m ≤ v) do
                  throw (IO.userError
                    s!"{where_}: no cutoff, yet kept {(i, m)} of {vals} isn't exact")
  return betterSuffix

/-- The first optimal index by brute force, for comparison with the pruned search. -/
private meta def firstOptimal (p : Bool) (ts : List (GameTree V)) : Option (ℕ × V) :=
  match childValues p ts with
  | [] => none
  | v :: vs =>
      some ((List.zip (List.range' 1 vs.length) vs).foldl (fun best q =>
        if (if p then best.2 < q.2 else q.2 < best.2) then q else best) (0, v))

/-- Check the full-window best move of a node against brute force and against the fail-soft search
of that node, for both players. -/
private meta def checkBest (label : String) (ts : List (GameTree V)) : IO Unit := do
  for p in [true, false] do
    let best := bestMoveList p ts
    let soft := alphaBetaSoft p ⊥ ⊤ (.node ts)
    unless best.ret == firstOptimal p ts && best.time == soft.time do
      throw (IO.userError
        s!"{label}, player {p}: best {best.ret} in {best.time} leaves, \
          brute force {firstOptimal p ts}, fail-soft {soft.ret} in {soft.time}")

-- A cutoff move really can fail to be the best move in the whole list. The window only asked the
-- maximizer for something reaching 50, so the scan stops at 60 and never sees the 90; the dual
-- stops at 40 without seeing the 10.
#eval do
  unless (alphaBetaSoftBestMoveList true (val 10) (val 50) [lf 60, lf 90]).ret ==
        some (0, val 60) &&
      alphaBetaSoftBestMoveListExamined true (val 10) (val 50) [lf 60, lf 90] == 1 &&
      (alphaBetaSoftBestMoveList false (val 50) (val 90) [lf 40, lf 10]).ret ==
        some (0, val 40) &&
      alphaBetaSoftBestMoveListExamined false (val 50) (val 90) [lf 40, lf 10] == 1 do
    throw (IO.userError "cutoff fixtures")
  IO.println "cutoffs: the scan stops at a good-enough move and doesn't claim the suffix"

-- No child beats the bound, so there's no move to remember, although the fail-soft accumulator
-- still knows how far outside the window the children landed. The leaf counts agree either way.
#eval do
  let ts := [lf 3, lf 7, lf 5]
  let us := [lf 97, lf 93, lf 95]
  unless (alphaBetaSoftBestMoveList true (val 10) (val 20) ts).ret == none &&
      (alphaBetaSoftList true (val 10) (val 20) ⊥ ts).ret == val 7 &&
      (alphaBetaSoftBestMoveList true (val 10) (val 20) ts).time ==
        (alphaBetaSoftList true (val 10) (val 20) ⊥ ts).time &&
      (alphaBetaSoftBestMoveList false (val 80) (val 90) us).ret == none &&
      (alphaBetaSoftList false (val 80) (val 90) ⊤ us).ret == val 93 do
    throw (IO.userError "no improving move fixtures")
  IO.println "no improving move: the scan says none, the accumulator keeps its sharper bound"

-- Ties go to the earliest child, including the boundary case that needs the fallback and the
-- full-window cutoff that prunes a tying suffix.
#eval do
  unless (bestMoveList true [lf 3, lf 3, lf 1]).ret == some (0, val 3) &&
      (bestMoveList false [lf 3, lf 3, lf 7]).ret == some (0, val 3) &&
      (bestMoveList true [lf 0, lf 0, lf 0]).ret == some (0, val 0) &&
      (bestMoveList false [lf 100, lf 100]).ret == some (0, val 100) &&
      (bestMoveList true [lf 10, lf 100, lf 100]).ret == some (1, val 100) &&
      alphaBetaSoftBestMoveListExamined true ⊥ ⊤ [lf 10, lf 100, lf 100] == 2 &&
      (bestMoveList false [lf 10, lf 0, lf 0]).ret == some (1, val 0) &&
      (bestMoveList true ([] : List (GameTree V))).ret == none &&
      (bestMove true (lf 42)).ret == none && (bestMove true (lf 42)).time == 0 &&
      (bestMove false (.node ([] : List (GameTree V)))).ret == none do
    throw (IO.userError "tie and boundary fixtures")
  IO.println "ties: the earliest optimal child wins, at ⊥ and ⊤ included"

-- The degenerate order is where the top-level leaf count needs its hypothesis. The fail-soft
-- accumulator starts at the cutoff and stops after one child; the scan's bound can't be beaten, so
-- it searches both. The move itself is still the first optimal one.
#eval do
  let ts : List (GameTree (Fin 1)) := [.leaf 0, .leaf 0]
  unless (bestMoveList true ts).ret == some (0, 0) &&
      (bestMoveList true ts).time == 2 &&
      (alphaBetaSoft true ⊥ ⊤ (.node ts)).time == 1 do
    throw (IO.userError "degenerate order fixture")
  IO.println "degenerate order: the move is right and the leaf counts show why ⊥ < ⊤ is asked"

-- Pruning saves leaves at the root's children, not only inside them, and the move survives it.
#eval do
  let t : GameTree V :=
    .node [.node [lf 3, lf 12, lf 8], .node [lf 2, lf 4, lf 6], .node [lf 14, lf 5, lf 2]]
  unless (bestMove true t).ret == some (0, val 3) && (bestMove true t).time == 7 &&
      leaves t == 9 && (bestMove false t).ret == some (1, val 6) &&
      principalVariation true t == [0, 0] && follow t (principalVariation true t) == some (val 3) do
    throw (IO.userError
      s!"pruned root: maximizer {(bestMove true t).ret} in {(bestMove true t).time} leaves, \
        minimizer {(bestMove false t).ret}, line {principalVariation true t}")
  IO.println "pruned root: 7 of 9 leaves, first optimal move for both players, line [0, 0]"

#eval do
  let fixtures : List (String × List (GameTree V)) :=
    [("three subtrees",
        [.node [lf 3, lf 12, lf 8], .node [lf 2, lf 4, lf 6], .node [lf 14, lf 5, lf 2]]),
      ("no moves", []),
      ("empty children", [.node [], lf 42, .node [.node []]]),
      ("chain of single moves", [.node [.node [.node [lf 42]]]]),
      ("deep cutoff", [.node [.node [lf 5, lf 6], .node [lf 7, lf 4, lf 5]],
        .node [.node [lf 3]], .node [.node [lf 6], .node [lf 6, lf 9]]]),
      ("ties everywhere", [.node [lf 50, lf 50], .node [lf 50, lf 50]]),
      ("boundary spread", [lf 0, lf 100, lf 0, lf 100])]
  let mut better := 0
  for (label, ts) in fixtures do
    better := better + (← checkScan label ts)
    checkBest label ts
  IO.println s!"fixtures: every window honest for both players, \
    {better} cutoffs hid a better move in the suffix"

/-! ### Play, principal variations, and outcome trees -/

/-- An opponent that plays the last child. -/
private meta def lastStrategy {β : Type} : Strategy β := fun _ t =>
  match t with
  | .leaf _ => 0
  | .node ts => ts.length - 1

/-- An opponent whose move depends on how play got where it is. -/
private meta def historyStrategy {β : Type} : Strategy β := fun h t =>
  match t with
  | .leaf _ => 0
  | .node ts => if ts.length == 0 then 0 else (h.sum + h.length + 1) % ts.length

/-- Check the principal variation and both one-sided guarantees of a tree without empty nodes,
with either player to move and against opponents that use the history. -/
private meta def checkPlay (label : String) (t : GameTree V) : IO Unit := do
  unless decide t.NoEmptyNodes do
    throw (IO.userError s!"{label}: the fixture has an empty node")
  for p in [true, false] do
    let line := principalVariation p t
    unless follow t line == some (minimax p t) do
      throw (IO.userError
        s!"{label}, player {p}: line {line} reaches {follow t line}, minimax {minimax p t}")
    for opponent in [lastStrategy, historyStrategy, optimalStrategy (!p)] do
      let fuel := t.height + 1
      let maxLine := playMovesFuel (optimalStrategy true) opponent fuel p [] t
      let minLine := playMovesFuel opponent (optimalStrategy false) fuel p [] t
      match follow t maxLine, follow t minLine with
      | some x, some y =>
          unless minimax p t ≤ x && y ≤ minimax p t do
            throw (IO.userError
              s!"{label}, player {p}: maximizer reached {x}, minimizer held play to {y}, \
                minimax {minimax p t}")
      | _, _ => throw (IO.userError s!"{label}, player {p}: play didn't reach a leaf")

-- An empty node has a conventional value and no line to a leaf, which is why the specification
-- asks for the invariant instead of totalizing its way around it.
#eval do
  let t : GameTree V := .node [.node [], lf 42]
  unless minimax true t == 100 && (bestMove true t).ret == some (0, val 100) &&
      !decide t.NoEmptyNodes && follow t (principalVariation true t) == none do
    throw (IO.userError "empty node fixture")
  IO.println "empty node: the value and move are there, a path to a leaf isn't"

private meta def outcomeLeaf (x : GameOutcome) : GameTree GameOutcome := .leaf x

/-- A drawn tree: the maximizer must go left, and there the minimizer holds the draw. -/
private meta def drawTree : GameTree GameOutcome :=
  .node [.node [outcomeLeaf .maxWin, outcomeLeaf .draw],
    .node [outcomeLeaf .draw, outcomeLeaf .minWin]]

/-- A tree worth the maximizer's win, a drawn tree, and a tree worth the minimizer's win. -/
private meta def outcomeTrees : List (String × GameTree GameOutcome × GameOutcome) :=
  [("maximizer wins",
      .node [.node [outcomeLeaf .maxWin, outcomeLeaf .draw],
        .node [outcomeLeaf .maxWin, outcomeLeaf .maxWin]], .maxWin),
    ("draw", drawTree, .draw),
    ("minimizer wins",
      .node [.node [outcomeLeaf .minWin, outcomeLeaf .draw],
        .node [outcomeLeaf .minWin, outcomeLeaf .minWin]], .minWin)]

#eval do
  for q in outcomeTrees do
    let (label, t, expected) := q
    unless (decide (GameTree.NoEmptyNodes t)) && minimax true t == expected &&
        follow t (principalVariation true t) == some expected &&
        follow t (principalVariation false t) == some (minimax false t) do
      throw (IO.userError
        s!"{label}: maximizer first {minimax true t} along {principalVariation true t}, \
          minimizer first {minimax false t} along {principalVariation false t}")
    IO.println s!"{label}: value {expected}, line {principalVariation true t}; \
      with the minimizer first, value {minimax false t}, line {principalVariation false t}"
  -- The drawn tree is the case the statement refuses to blur: both sides playing optimally draws,
  -- and a minimizer that blunders against the optimal maximizer doesn't.
  let t := drawTree
  let blunder := playMovesFuel (optimalStrategy true) (fun _ _ => 0) (t.height + 1) true [] t
  unless principalVariation true t == [0, 1] && follow t blunder == some GameOutcome.maxWin do
    throw (IO.userError s!"drawn tree: line {principalVariation true t}, blunder {blunder}")
  IO.println "drawn tree: optimal play draws along [0, 1], a blunder still loses"

/-- A pseudo-random tree from seed `s`, branching 0 to 3 and depth at most `d`. Empty inner nodes
occur, since the scan and the best move have to cope with them. -/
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

/-- The same generator with a move at every node, for completed play. -/
private meta def randNoEmpty (s : ℕ) : ℕ → ℕ × GameTree V
  | 0 => ((s * 1103515245 + 12345) % 2147483648, lf (s % 101))
  | d + 1 =>
    let s := (s * 1103515245 + 12345) % 2147483648
    if s % 6 == 0 then (s, lf (s / 7 % 101)) else
    let k := s / 11 % 3 + 1
    let (s, ts) := (List.range k).foldl (fun (acc : ℕ × List (GameTree V)) _ =>
      let (s', t) := randNoEmpty acc.1 d
      (s', acc.2 ++ [t])) (s, [])
    (s, .node ts)

#eval do
  let mut better := 0
  for i in [0:200] do
    let (_, t) := rand (i * 7919 + 1) 5
    let ts := match t with | .node ts => ts | .leaf _ => [t]
    better := better + (← checkScan s!"random {i}" ts)
    checkBest s!"random {i}" ts
    let (_, u) := randNoEmpty (i * 104729 + 7) 5
    checkPlay s!"random play {i}" u
  unless 0 < better do
    throw (IO.userError "no cutoff hid a better move, so the fixtures aren't exercising it")
  IO.println s!"200 pseudo-random trees: honest scans and exact best moves for both players, \
    {better} cutoffs with a better move in the suffix; 200 more played out to leaves"

/-! Closed checks -/

example {a b : V} (ts : List (GameTree V)) (h : a < b) :
    BestMoveMaxSpec a b ts (alphaBetaSoftBestMoveList true a b ts).ret ∧
      BestMoveMinSpec a b ts (alphaBetaSoftBestMoveList false a b ts).ret :=
  ⟨alphaBetaSoftBestMoveList_true_spec ts h, alphaBetaSoftBestMoveList_false_spec ts h⟩

example {a b m : V} (ts : List (GameTree V)) (h : max m a < b) :
    (alphaBetaSoftBestMoveList true (max m a) b ts).time =
        (alphaBetaSoftList true a b m ts).time ∧
      (alphaBetaSoftBestMoveList true (max m a) b ts).ret.map Prod.snd =
        if max m a < (alphaBetaSoftList true a b m ts).ret
        then some (alphaBetaSoftList true a b m ts).ret else none :=
  ⟨alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList ts h,
    alphaBetaSoftBestMoveList_true_map_snd ts h⟩

example {p : Bool} {ts : List (GameTree V)} {i : ℕ} {m : V}
    (h : (bestMoveList p ts).ret = some (i, m)) :
    IsFirstBestMove p ts i m ∧ m = minimaxList p ts :=
  ⟨bestMoveList_spec h, bestMoveList_snd h⟩

example (p : Bool) (ts : List (GameTree V)) :
    (bestMove p (.node ts)).time = (alphaBetaSoft p ⊥ ⊤ (.node ts)).time :=
  bestMove_node_time_eq_alphaBetaSoft (by decide) ts

example {p : Bool} {t : GameTree V} (ht : t.NoEmptyNodes) :
    PathToLeaf t (principalVariation p t) (minimax p t) :=
  principalVariation_pathToLeaf p ht

example {τ : Strategy V} (hτ : LegalStrategy τ) (p : Bool) {t : GameTree V}
    (ht : t.NoEmptyNodes) :
    ∃ moves v, Play (optimalStrategy true) τ p [] t moves v ∧
      PathToLeaf t moves v ∧ minimax p t ≤ v :=
  optimalStrategy_true_guarantees hτ p ht

example {p : Bool} {t : GameTree V} (ht : t.NoEmptyNodes) (c : V) :
    ((∃ σ, MaxForces p t (fun x => c ≤ x) σ) ↔ c ≤ minimax p t) ∧
      ((∃ τ, MinForces p t (fun x => x ≤ c) τ) ↔ minimax p t ≤ c) :=
  ⟨exists_maxForces_ge_iff ht c, exists_minForces_le_iff ht c⟩

/-- Zermelo's trichotomy, and the drawn line, at an arbitrary outcome tree. -/
example {p : Bool} {t : GameTree GameOutcome} (ht : t.NoEmptyNodes) :
    (∃ σ, MaxWinningStrategy p t σ) ↔ minimax p t = GameOutcome.maxWin :=
  exists_maxWinningStrategy_iff ht

example {p : Bool} {t : GameTree GameOutcome} (ht : t.NoEmptyNodes)
    (h : minimax p t = GameOutcome.draw) :
    PathToLeaf t (principalVariation p t) GameOutcome.draw ∧
      (¬∃ σ, MaxWinningStrategy p t σ) ∧ (¬∃ τ, MinWinningStrategy p t τ) := by
  refine ⟨principalVariation_draw ht h, ?_, ?_⟩
  · rcases zermelo (p := p) ht with ⟨h', -, -⟩ | ⟨-, -, -, hσ, -⟩ | ⟨h', -, -⟩
    · rw [h] at h'; cases h'
    · exact hσ
    · rw [h] at h'; cases h'
  · rcases zermelo (p := p) ht with ⟨h', -, -⟩ | ⟨-, -, -, -, hτ⟩ | ⟨h', -, -⟩
    · rw [h] at h'; cases h'
    · exact hτ
    · rw [h] at h'; cases h'

#print axioms alphaBetaSoftBestMoveList_true_spec
#print axioms alphaBetaSoftBestMoveList_false_spec
#print axioms alphaBetaSoftBestMoveList_true_time_eq_alphaBetaSoftList
#print axioms bestMoveList_spec
#print axioms bestMoveList_time_eq_alphaBetaSoft
#print axioms principalVariation_spec
#print axioms finite_threshold_determinacy
#print axioms zermelo

end Cslib.Algorithms.Lean.AlphaBeta
