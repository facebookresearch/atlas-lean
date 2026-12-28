/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.TranspositionTable
public meta import CSLibExt.Algorithms.Lean.GameTree.TranspositionTable

/-!
# Transposition-table tests

Executed fixtures, with values in `Fin 101` (`⊥ = 0`, `⊤ = 100`), following `FailSoftTests`. For
every window drawn from a grid, each run checks that uncached graph search has the fail-soft value
of the unfolding, crossed and single-point windows included. For the nonempty windows it also checks
Fishburn's relation for the cached and uncached results, that the cached search visits no more
positions than the uncached one, that every entry the search stored brackets its key's
depth-limited value, and that repeating the call — at the same window and at a narrower one —
does no work and leaves the table alone. A second routine threads one table through a
sequence of windows, so bound hits and narrowed searches see a genuinely warm table rather
than only the one a single search builds for its siblings.

The named fixtures pin the cases a grid can't name: a diamond where the shared position is searched
once, a cycle that terminates by depth, terminal and horizon scores, and the exact-depth and player
components of a key, where an entry for another subproblem mustn't be used. Pseudo-random graphs
with sharing, cycles, and repeated successors cover the shapes nobody chose by hand. Closed checks
instantiate the theorems, including the warm-against-cold counterexample.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- Check every entry of a table a search returned against the depth-limited value of its key. The
theorem says this for every key; a run can only look at the entries that exist, which is the part
worth seeing fail loudly. -/
private meta def checkEntries (label : String) (g : GameGraph ℕ V)
    (c : TranspositionTable ℕ V) : IO Unit := do
  for (k, e) in c do
    let v := graphValue g k.depth k.player k.position
    unless e.lo ≤ v && v ≤ e.hi do
      throw (IO.userError
        s!"{label}: entry for depth {k.depth}, player {k.player}, position {k.position} \
          is [{e.lo}, {e.hi}], value {v}")
    unless decide ((c.lookup k) = e) do
      throw (IO.userError s!"{label}: lookup doesn't return a stored entry")

/-- Run every single-window check on one graph search, and return how many windows made the table
save work, so a caller can see the savings aren't vacuous. -/
private meta def check (label : String) (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (x : ℕ)
    (quiet : Bool := false) : IO ℕ := do
  let v := graphValue g n p x
  let mut saved := 0
  unless (alphaBetaSoftCached g n p ⊥ ⊤ [] x).value == v &&
      (alphaBetaSoftUncached g n p ⊥ ⊤ x).value == v &&
      (alphaBetaSoftUncached g n p v v x).value == v do
    throw (IO.userError s!"{label}: full or single-point window isn't exact, value {v}")
  for a in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
    for b in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
      let a' := val a
      let b' := val b
      let u := alphaBetaSoftUncached g n p a' b' x
      unless u.value == (alphaBetaSoft p a' b' (graphTree g n x)).ret do
        throw (IO.userError
          s!"{label}: window [{a}, {b}]: uncached {u.value} isn't the unfolding's value")
      if a < b then
        let c := alphaBetaSoftCached g n p a' b' [] x
        unless decide (Fishburn a' b' v c.value) && decide (Fishburn a' b' v u.value) do
          throw (IO.userError s!"{label}: window [{a}, {b}]: cached {c.value}, value {v}")
        unless c.work ≤ u.work do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: cached {c.work} visits, uncached {u.work}")
        unless decide ((c.state.lookup ⟨n, p, x⟩).answers a' b') do
          throw (IO.userError s!"{label}: window [{a}, {b}]: own key doesn't answer")
        let again := alphaBetaSoftCached g n p a' b' c.state x
        let narrow := alphaBetaSoftCached g n p b' a' c.state x
        unless again.work == 0 && decide (again.state = c.state) && narrow.work == 0 do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: repeat did {again.work} work, \
              crossed narrow repeat {narrow.work}")
        checkEntries label g c.state
        if c.work < u.work then
          saved := saved + 1
  unless quiet do
    IO.println s!"{label}: value {v}, table saved work on {saved} windows, \
      {(alphaBetaSoftCached g n p ⊥ ⊤ [] x).work} of \
      {(alphaBetaSoftUncached g n p ⊥ ⊤ x).work} visits with the full window"
  return saved

/-- Thread one table through windows in an order chosen to leave bounds behind: narrow first, so
entries fail low or high, then wider, so later calls meet bound hits and narrowed searches rather
than exact entries everywhere. Every call still has to satisfy Fishburn's relation and beat or match
the uncached baseline. -/
private meta def checkWarm (label : String) (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (x : ℕ) :
    IO Unit := do
  let v := graphValue g n p x
  let mut c : TranspositionTable ℕ V := []
  for (a, b) in [(45, 55), (40, 60), (10, 50), (50, 90), (25, 75), (0, 100), (10, 90)] do
    let out := alphaBetaSoftCached g n p (val a) (val b) c x
    let u := alphaBetaSoftUncached g n p (val a) (val b) x
    unless decide (Fishburn (val a) (val b) v out.value) && out.work ≤ u.work do
      throw (IO.userError
        s!"{label}: warm window [{a}, {b}]: {out.value} in {out.work} visits, \
          uncached {u.work}, value {v}")
    checkEntries label g out.state
    c := out.state
  unless (alphaBetaSoftCached g n p ⊥ ⊤ c x).value == v do
    throw (IO.userError s!"{label}: warm full window isn't exact")

/-- A diamond: both replies to the root reach `3`, whose successors score `30` and `50`. -/
private meta def diamond : GameGraph ℕ V where
  successors
    | 0 => [1, 2]
    | 1 => [3]
    | 2 => [3]
    | 3 => [4, 5]
    | _ => []
  score
    | 4 => 30
    | 5 => 50
    | _ => 0

/-- A cycle: `1` can go back to `0` or concede the terminal `2`, which scores `70`. -/
private meta def cycle : GameGraph ℕ V where
  successors
    | 0 => [1]
    | 1 => [0, 2]
    | _ => []
  score
    | 2 => 70
    | _ => 10

/-- One concrete run, checked against cached work, uncached work, and the value. -/
private meta def expect (label : String) (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (x : ℕ)
    (value cached uncached : ℕ) : IO Unit := do
  let c := alphaBetaSoftCached g n p ⊥ ⊤ [] x
  let u := alphaBetaSoftUncached g n p ⊥ ⊤ x
  unless c.value == val value && c.work == cached && u.value == val value &&
      u.work == uncached do
    throw (IO.userError
      s!"{label}: cached {c.value} in {c.work}, uncached {u.value} in {u.work} \
        (wanted {value} in {cached} and {uncached})")
  IO.println s!"{label}: value {c.value}, {c.work} visits cached, {u.work} uncached"

-- The shared position is searched once: the second arrival at `3`, at the same remaining depth with
-- the same player to move, finds the exact entry the first arrival stored.
#eval expect "diamond" diamond 3 true 0 50 6 9

-- Cycles terminate because the depth runs out. Each return to `0` carries strictly less depth, so
-- it names a different key, and no key repeats here, which is why the table saves nothing.
#eval expect "cycle" cycle 6 true 0 10 10 10

-- A bound that isn't exact also earns its storage, on both sides.
#eval do
  let low := alphaBetaSoftCached diamond 1 true 0 40 [] 3
  let high := alphaBetaSoftCached diamond 1 false 40 100 [] 3
  unless low.value == 50 &&
      decide ((low.state.lookup ⟨1, true, 3⟩) = (⟨50, 100⟩ : TranspositionBounds V)) &&
      (alphaBetaSoftCached diamond 1 true 0 50 [] 3).work == 3 &&
      (alphaBetaSoftCached diamond 1 true 0 50 low.state 3).work == 0 do
    throw (IO.userError s!"lower bound: {low.value}, {repr (low.state.lookup ⟨1, true, 3⟩)}")
  unless high.value == 30 &&
      decide ((high.state.lookup ⟨1, false, 3⟩) = (⟨0, 30⟩ : TranspositionBounds V)) &&
      (alphaBetaSoftCached diamond 1 false 30 100 high.state 3).work == 0 do
    throw (IO.userError s!"upper bound: {high.value}, {repr (high.state.lookup ⟨1, false, 3⟩)}")
  IO.println "bounds: a fail-high search stores [50, 100], a fail-low one [0, 30], \
    and each settles a later call"

-- Exact depth and player are part of the subproblem, so entries for another depth or the other
-- player mustn't answer a call. The chain is worth `0` one move deep and `90` two moves deep.
#eval do
  let chain : GameGraph ℕ V :=
    { successors := fun | 0 => [1] | 1 => [2] | _ => [],
      score := fun | 2 => 90 | _ => 0 }
  let shallow := alphaBetaSoftCached chain 1 true ⊥ ⊤ [] 0
  let deep := alphaBetaSoftCached chain 2 true ⊥ ⊤ shallow.state 0
  unless shallow.value == 0 && deep.value == 90 && deep.work == 3 do
    throw (IO.userError s!"exact depth: shallow {shallow.value}, deep {deep.value} in {deep.work}")
  let fork : GameGraph ℕ V :=
    { successors := fun | 0 => [1, 2] | _ => [],
      score := fun | 1 => 20 | 2 => 80 | _ => 0 }
  let maxOut := alphaBetaSoftCached fork 1 true ⊥ ⊤ [] 0
  let minOut := alphaBetaSoftCached fork 1 false ⊥ ⊤ maxOut.state 0
  unless maxOut.value == 80 && minOut.value == 20 && 0 < minOut.work do
    throw (IO.userError s!"player key: max {maxOut.value}, min {minOut.value}")
  IO.println "keys: another depth and the other player are other subproblems"

-- Terminal positions score rather than giving ⊥ or ⊤, the horizon scores too, and a miss reads as
-- vacuous bounds. Update replaces the entry lookup would have found, duplicates included.
#eval do
  let g : GameGraph ℕ V := { successors := fun _ => [], score := fun _ => 42 }
  unless graphValue g 5 true 0 == 42 && graphValue g 5 false 0 == 42 &&
      graphValue diamond 0 true 0 == 0 &&
      decide (TranspositionTable.lookup ([] : TranspositionTable ℕ V) ⟨3, true, 0⟩ =
        (⟨⊥, ⊤⟩ : TranspositionBounds V)) do
    throw (IO.userError "terminal, horizon, or miss")
  let c : TranspositionTable ℕ V :=
    [(⟨1, true, 0⟩, ⟨10, 90⟩), (⟨1, true, 0⟩, ⟨20, 80⟩), (⟨2, true, 0⟩, ⟨30, 70⟩)]
  unless decide ((c.update ⟨1, true, 0⟩ ⟨40, 60⟩).lookup ⟨1, true, 0⟩ =
          (⟨40, 60⟩ : TranspositionBounds V)) &&
      decide ((c.update ⟨1, true, 0⟩ ⟨40, 60⟩).lookup ⟨2, true, 0⟩ =
        (⟨30, 70⟩ : TranspositionBounds V)) &&
      decide ((⟨40, 60⟩ : TranspositionBounds V).refine 0 100 50 =
        (⟨50, 50⟩ : TranspositionBounds V)) &&
      decide ((⟨40, 60⟩ : TranspositionBounds V).answers 60 90) do
    throw (IO.userError "update, refine, or answers")
  IO.println "table: misses are vacuous, update replaces the first entry, refinement can be exact"

#eval do
  let fixtures : List (String × GameGraph ℕ V × ℕ × Bool × ℕ) :=
    [("diamond (maximizer)", diamond, 3, true, 0),
      ("diamond (minimizer)", diamond, 3, false, 0),
      ("diamond, depth to spare", diamond, 6, true, 0),
      ("cycle", cycle, 6, true, 0),
      ("cycle (minimizer)", cycle, 7, false, 1),
      ("self loop",
        { successors := fun | 0 => [0, 1] | _ => [], score := fun | 1 => 65 | _ => 15 },
        5, true, 0),
      ("repeated successors",
        { successors := fun | 0 => [1, 1, 1] | 1 => [2, 3] | _ => [],
          score := fun | 2 => 35 | 3 => 55 | _ => 0 },
        2, true, 0),
      ("terminal root", { successors := fun _ => [], score := fun _ => 42 }, 4, true, 0),
      ("horizon", diamond, 0, true, 0),
      ("wide sharing",
        { successors := fun
            | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [5, 6] | 3 => [4, 6]
            | 4 => [7, 8] | 5 => [8, 9] | 6 => [7, 9] | _ => [],
          score := fun x => val (x * 13 % 101) },
        3, true, 0)]
  for (label, g, n, p, x) in fixtures do
    let _ ← check label g n p x
    checkWarm label g n p x

/-- A pseudo-random graph on twelve positions. Successors are drawn from the whole position set, so
sharing, cycles, self loops, and repeated successors all occur without anyone arranging them. -/
private meta def randGraph (seed : ℕ) : GameGraph ℕ V where
  successors x :=
    if x < 12 then
      let s := (seed * 1103515245 + x * 12345 + 6789) % 2147483648
      if s % 7 == 0 then []
      else (List.range (s / 11 % 3 + 1)).map fun i => (s / (i + 3) + i * 5 + x) % 12
    else []
  score x := val ((seed * 31 + x * 37) % 101)

#eval do
  let mut saved := 0
  for i in [0:150] do
    let g := randGraph (i * 7919 + 1)
    saved := saved + (← check s!"random {i}" g (3 + i % 3) (i % 2 == 0) (i % 12)
      (quiet := true))
    if i < 40 then
      checkWarm s!"random {i}" g (3 + i % 3) (i % 2 == 0) (i % 12)
  unless 0 < saved do
    throw (IO.userError "the table never saved work, so the graphs aren't exercising it")
  IO.println s!"150 pseudo-random graphs: Fishburn, entry validity, free repeats, and no more \
    work than uncached on every window, with work saved on {saved} graph-window pairs; \
    warm sequences on the first 40"

/-! Closed checks -/

example (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (x : ℕ) :
    graphValue g n p x = minimax p (graphTree g n x) :=
  rfl

example {g : GameGraph ℕ V} {n : ℕ} {p : Bool} {a b : V} {c : TranspositionTable ℕ V} {x : ℕ}
    (hab : a < b) (hvalid : c.Valid g) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftCached g n p a b c x).value ∧
      (alphaBetaSoftCached g n p a b c x).state.Valid g ∧
      ((alphaBetaSoftCached g n p a b c x).state.lookup ⟨n, p, x⟩).answers a b ∧
      (alphaBetaSoftCached g n p a b (alphaBetaSoftCached g n p a b c x).state x).work = 0 :=
  ⟨alphaBetaSoftCached_fishburn hab hvalid,
    TranspositionTable.Valid.alphaBetaSoftCached hab hvalid,
    alphaBetaSoftCached_answers hab hvalid,
    (alphaBetaSoftCached_repeat hab hvalid).1⟩

example {g : GameGraph ℕ V} {n : ℕ} {p : Bool} {c : TranspositionTable ℕ V} {x : ℕ}
    (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p ⊥ ⊤ c x).value = graphValue g n p x ∧
      (alphaBetaSoftCached g n p ⊥ ⊤ [] x).value = minimax p (graphTree g n x) :=
  ⟨alphaBetaSoftCached_bot_top hvalid, alphaBetaSoftCached_empty_bot_top⟩

example (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (a b : V) (x : ℕ) (hab : a < b) :
    (alphaBetaSoftUncached g n p a b x).value = (alphaBetaSoft p a b (graphTree g n x)).ret ∧
      Fishburn a b (graphValue g n p x) (alphaBetaSoftUncached g n p a b x).value :=
  ⟨alphaBetaSoftUncached_value g n p a b x, alphaBetaSoftUncached_fishburn hab⟩

example {g : GameGraph ℕ V} {n : ℕ} {p : Bool} {a b a' b' : V}
    {c : TranspositionTable ℕ V} {x : ℕ}
    (ha : a' ≤ a) (hb : b ≤ b') (hab : a < b) (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p a b c x).work ≤ (alphaBetaSoftUncached g n p a' b' x).work ∧
      (alphaBetaSoftCached g n p a b c x).work ≤ (alphaBetaSoftUncached g n p a b x).work :=
  ⟨alphaBetaSoftCached_work_le_alphaBetaSoftUncached_of_nested g n ha hb hab hvalid,
    alphaBetaSoftCached_work_le_alphaBetaSoftUncached hab hvalid⟩

example (c : TranspositionTable ℕ V) (k : TranspositionKey ℕ) (e : TranspositionBounds V)
    (g : GameGraph ℕ V) :
    (c.update k e).lookup k = e ∧ TranspositionTable.Valid g [] :=
  ⟨TranspositionTable.lookup_update_self c k e, TranspositionTable.Valid.empty g⟩

/-- Validity alone doesn't make a warm table beat a cold one, which is why the work theorem
compares against no table. -/
example :
    (∃ (g : GameGraph ℕ V) (c : TranspositionTable ℕ V),
      c.Valid g ∧ (alphaBetaSoftCached g 3 true ⊥ ⊤ [] 0).work = 6 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ c 0).work = 8 ∧
        (alphaBetaSoftUncached g 3 true ⊥ ⊤ 0).work = 9 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ [] 0).value = 10 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ c 0).value = 10) ∧
      ¬ ∀ {g : GameGraph ℕ (Fin 101)} {n : ℕ} {p : Bool}
          {c : TranspositionTable ℕ (Fin 101)} {x : ℕ},
          c.Valid g →
            (alphaBetaSoftCached g n p ⊥ ⊤ c x).work ≤
              (alphaBetaSoftCached g n p ⊥ ⊤ [] x).work :=
  ⟨exists_alphaBetaSoftCached_work_gt_empty, not_forall_alphaBetaSoftCached_work_le_empty⟩

#print axioms alphaBetaSoftCached_fishburn
#print axioms alphaBetaSoftCached_bot_top
#print axioms alphaBetaSoftUncached_value
#print axioms alphaBetaSoftCached_repeat
#print axioms alphaBetaSoftCached_work_le_alphaBetaSoftUncached
#print axioms exists_alphaBetaSoftCached_work_gt_empty
#print axioms not_forall_alphaBetaSoftCached_work_le_empty

end Cslib.Algorithms.Lean.AlphaBeta
