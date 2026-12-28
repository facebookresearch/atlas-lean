/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.Heuristic
public meta import CSLibExt.Algorithms.Lean.GameTree.Heuristic

/-!
# Variable-depth heuristic tree tests

Executed fixtures, with values in `Fin 101` (`⊥ = 0`, `⊤ = 100`), following the other game-tree
tests. The central routine builds a tree under a stopping rule and checks it against an independent
walk of the graph that collects the frontier positions: the leaves of the built tree have to be the
scores of exactly those positions, in order, with the height inside the cap, no empty inner nodes,
and no more leaves than the uniform unfolding. It also checks that never stopping rebuilds
`graphTree` tree for tree, that fail-soft search satisfies Fishburn's relation for the heuristic
value on every nonempty window in a grid, and that the principal variation really leads to a leaf
worth that value.

The named fixtures are the ones with a story. A tactical graph has a line that looks winning until
it's expanded and a quiet line that doesn't need expanding, so a rule that spends its depth on the
first line chooses differently from a shallow uniform search, with fewer leaves than the deep
uniform one. Other fixtures pin a heuristic that's simply wrong, an exact frontier surrounded by
wrong scores, a cycle, a terminal root, and a rule that stops at the root. Pseudo-random graphs
with several rules cover the shapes nobody chose.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- The frontier positions of a build, with the depth remaining at each, collected by walking the
graph directly rather than by reading the tree back. -/
private meta def frontier (g : GameGraph ℕ V) (stop : StoppingRule ℕ) :
    ℕ → ℕ → List (ℕ × ℕ)
  | 0, x => [(0, x)]
  | n + 1, x =>
      if stop (n + 1) x || (g.successors x).isEmpty then [(n + 1, x)]
      else (g.successors x).flatMap (frontier g stop n)

/-- Leaf values of a tree, left to right. -/
private meta def leafValues : GameTree V → List V
  | .leaf x => [x]
  | .node ts => ts.flatMap leafValues

/-- Structural equality of trees, since `GameTree` has no decidable equality instance. -/
private meta def treeEq : GameTree V → GameTree V → Bool
  | .leaf x, .leaf y => x == y
  | .node ts, .node us => treesEq ts us
  | _, _ => false
where
  treesEq : List (GameTree V) → List (GameTree V) → Bool
    | [], [] => true
    | t :: ts, u :: us => treeEq t u && treesEq ts us
    | _, _ => false

/-- Follow child indices to a leaf, if they really lead to one. -/
private meta def follow : GameTree V → List ℕ → Option V
  | .leaf x, [] => some x
  | .node ts, i :: moves => ts[i]?.bind fun t => follow t moves
  | _, _ => none

/-- Run every structural and search check on one build. Returns how many leaves the rule removed
from the uniform unfolding, so a caller can see the rules aren't vacuous. -/
private meta def check (label : String) (g : GameGraph ℕ V) (stop : StoppingRule ℕ)
    (n : ℕ) (p : Bool) (x : ℕ) (quiet : Bool := false) : IO ℕ := do
  let t := heuristicTree g stop n x
  let v := heuristicValue g stop n p x
  let front := frontier g stop n x
  unless leafValues t == front.map (g.score ·.2) do
    throw (IO.userError s!"{label}: leaves {leafValues t} aren't the frontier scores \
      {front.map (g.score ·.2)}")
  unless front.all (·.1 ≤ n) && decide t.NoEmptyNodes && t.height ≤ n &&
      leaves t ≤ leaves (graphTree g n x) do
    throw (IO.userError s!"{label}: height {t.height}, {leaves t} leaves, cap {n}")
  unless treeEq (heuristicTree g (fun _ _ => false) n x) (graphTree g n x) &&
      heuristicValue g (fun _ _ => false) n p x == graphValue g n p x do
    throw (IO.userError s!"{label}: never stopping doesn't rebuild the uniform unfolding")
  unless (alphaBetaSoft p ⊥ ⊤ t).ret == v &&
      follow t (principalVariation p t) == some v do
    throw (IO.userError s!"{label}: value {v}, principal variation {principalVariation p t}")
  for a in [0, 10, 25, 40, 50, 60, 75, 90] do
    for b in [10, 25, 40, 50, 60, 75, 90, 100] do
      if a < b then
        unless decide (Fishburn (val a) (val b) v (alphaBetaSoft p (val a) (val b) t).ret) do
          throw (IO.userError s!"{label}: Fishburn fails on window [{a}, {b}], value {v}")
  unless quiet do
    IO.println s!"{label}: value {v}, height {t.height} of cap {n}, {leaves t} leaves against \
      {leaves (graphTree g n x)} uniform, frontier {front}"
  return leaves (graphTree g n x) - leaves t

/-- A refutation two plies down one line, and a quiet position down the other. Position `1` scores
`70` and is worth `10`; position `2` scores `50` and is worth `45`. -/
private meta def tactical : GameGraph ℕ V where
  successors
    | 0 => [1, 2]
    | 1 => [3]
    | 3 => [6]
    | 2 => [4, 5]
    | _ => []
  score
    | 0 => 50
    | 1 => 70
    | 3 => 70
    | 6 => 10
    | 2 => 50
    | 4 => 55
    | 5 => 45
    | _ => 0

/-- Stop at the quiet position `2`, once the search has spent at least one ply getting there. -/
private meta def quietRule : StoppingRule ℕ := fun r x => decide (r ≤ 2) && x == 2

-- Spending depth where the position is tactical changes the move. One uniform ply believes the
-- `70` and chooses position `1`; the variable-depth build expands that line to its refutation,
-- stops at the quiet position, and chooses it instead, with two leaves against the deep uniform
-- tree's three and a height that still reaches the cap in the line that needed it.
#eval do
  let _ ← check "tactical" tactical quietRule 3 true 0
  let t := heuristicTree tactical quietRule 3 0
  unless heuristicValue tactical quietRule 3 true 0 == 50 && leaves t == 2 &&
      t.height == 3 && leaves (graphTree tactical 3 0) == 3 &&
      graphValue tactical 3 true 0 == 45 &&
      (bestMove true t).ret == some (1, 50) && principalVariation true t == [1] do
    throw (IO.userError s!"tactical: best move {(bestMove true t).ret}")
  unless graphValue tactical 1 true 0 == 70 &&
      (bestMove true (graphTree tactical 1 0)).ret == some (0, 70) do
    throw (IO.userError "tactical: the shallow uniform search doesn't take the bait")
  IO.println "tactical: one uniform ply chooses the refuted line at 70, the variable-depth \
    build chooses the quiet line at 50 with two leaves"

-- A heuristic can just be wrong, and the search is exact for the approximation anyway. Stopping at
-- position `1` believes its `70`, although the line is worth `10` and the game `45`.
#eval do
  let credulous : StoppingRule ℕ := fun _ x => x == 1
  let _ ← check "wrong heuristic" tactical credulous 3 true 0
  unless heuristicValue tactical credulous 3 true 0 == 70 &&
      graphValue tactical 3 true 0 == 45 do
    throw (IO.userError "wrong heuristic: the approximation isn't wrong in the expected way")

-- An exact frontier is enough, however wrong the scores are elsewhere. Position `2` now scores its
-- true `45`, while the root scores `0` and position `1` scores `100`; neither score occurs in the
-- tree, and the heuristic value is the value of the finished game.
#eval do
  let exact : GameGraph ℕ V :=
    { tactical with score := fun | 2 => 45 | 0 => 0 | 1 => 100 | x => tactical.score x }
  let _ ← check "exact frontier" exact quietRule 3 true 0
  unless heuristicValue exact quietRule 3 true 0 == 45 &&
      heuristicValue exact quietRule 3 true 0 == graphValue exact 3 true 0 do
    throw (IO.userError "exact frontier: the value isn't the finished game's value")

#eval do
  let cycle : GameGraph ℕ V :=
    { successors := fun | 0 => [1] | 1 => [0, 2] | _ => [],
      score := fun | 2 => 70 | _ => 10 }
  let _ ← check "cycle" cycle (fun r _ => decide (r ≤ 2)) 6 true 0
  let _ ← check "cycle, never stopping" cycle (fun _ _ => false) 6 false 1
  let _ ← check "terminal root" { successors := fun _ => [], score := fun _ => 42 }
    (fun _ _ => false) 4 true 0
  let _ ← check "stops at the root" tactical (fun _ _ => true) 5 true 0
  unless leaves (heuristicTree tactical (fun _ _ => true) 5 0) == 1 &&
      heuristicValue tactical (fun _ _ => true) 5 true 0 == 50 &&
      heuristicValue tactical (fun _ _ => false) 0 true 0 == 50 do
    throw (IO.userError "root and horizon leaves don't carry the root score")
  IO.println "boundaries: cycles finish by cap, terminal and stopped roots are single leaves"

/-- A pseudo-random graph on twelve positions, as in the transposition-table tests: sharing,
cycles, self loops, and repeated successors all occur without anyone arranging them. -/
private meta def randGraph (seed : ℕ) : GameGraph ℕ V where
  successors x :=
    if x < 12 then
      let s := (seed * 1103515245 + x * 12345 + 6789) % 2147483648
      if s % 7 == 0 then []
      else (List.range (s / 11 % 3 + 1)).map fun i => (s / (i + 3) + i * 5 + x) % 12
    else []
  score x := val ((seed * 31 + x * 37) % 101)

/-- Rules of the shapes a game program writes: never, always, by remaining depth alone, by
position alone, and by both together. -/
private meta def rules : List (String × StoppingRule ℕ) :=
  [("never", fun _ _ => false),
    ("always", fun _ _ => true),
    ("depth", fun r _ => decide (r ≤ 1)),
    ("position", fun _ x => x % 3 == 0),
    ("both", fun r x => decide (r ≤ 2) && x % 2 == 0),
    ("late positions", fun r x => decide (r ≤ 3) && decide (6 ≤ x))]

#eval do
  let mut removed := 0
  let mut varied := 0
  for i in [0:120] do
    let g := randGraph (i * 7919 + 1)
    let (name, stop) := rules[i % rules.length]!
    let n := 3 + i % 3
    removed := removed + (← check s!"random {i} ({name})" g stop n (i % 2 == 0) (i % 12)
      (quiet := true))
    -- A build whose frontier sits at more than one remaining depth really is variable-depth.
    let depths := (frontier g stop n (i % 12)).map Prod.fst |>.dedup
    if 1 < depths.length then
      varied := varied + 1
  unless 0 < removed && 0 < varied do
    throw (IO.userError s!"the rules never bit: {removed} leaves removed, {varied} varied")
  IO.println s!"120 pseudo-random graphs across six rules: frontier leaves, height, uniform case, \
    Fishburn on every window in the grid, and principal variations, with {removed} leaves \
    removed in total \
    and {varied} builds whose frontier sits at several depths"

/-! Closed checks -/

example (g : GameGraph ℕ V) (n : ℕ) (x : ℕ) :
    heuristicTree g (fun _ _ => false) n x = graphTree g n x :=
  heuristicTree_neverStop g n x

example {g : GameGraph ℕ V} {stop : StoppingRule ℕ} {n : ℕ} {p : Bool} {x : ℕ}
    {moves : List ℕ} {a : V} (h : PathToLeaf (heuristicTree g stop n x) moves a) :
    (∃ m q z, HeuristicFrontier g stop n p x m q z ∧ a = g.score z) ∧
      (heuristicTree g stop n x).NoEmptyNodes ∧ (heuristicTree g stop n x).height ≤ n ∧
      leaves (heuristicTree g stop n x) ≤ leaves (graphTree g n x) :=
  ⟨exists_heuristicFrontier_of_pathToLeaf h, heuristicTree_noEmptyNodes g stop n x,
    heuristicTree_height_le g stop n x, leaves_heuristicTree_le_graphTree g stop n x⟩

example {g : GameGraph ℕ V} {stop : StoppingRule ℕ} {n : ℕ} {p : Bool} {x : ℕ}
    (hstop : stop (n + 1) x = false) (hsucc : g.successors x ≠ []) :
    ∃ i y, (g.successors x)[i]? = some y ∧
      (bestMove p (heuristicTree g stop (n + 1) x)).ret =
        some (i, heuristicValue g stop (n + 1) p x) ∧
      heuristicValue g stop n (!p) y = heuristicValue g stop (n + 1) p x :=
  exists_bestMove_heuristicTree hstop hsucc

/-- The two frontier bounds and exactness, at an arbitrary value function. -/
example {g : GameGraph ℕ V} {v : Bool → ℕ → V} (hv : g.IsValue v)
    {stop : StoppingRule ℕ} {n : ℕ} {p : Bool} {x : ℕ}
    (hlo : ∀ m q z, HeuristicFrontier g stop n p x m q z → v q z ≤ g.score z)
    (hhi : ∀ m q z, HeuristicFrontier g stop n p x m q z → g.score z ≤ v q z) :
    v p x ≤ heuristicValue g stop n p x ∧ heuristicValue g stop n p x ≤ v p x ∧
      heuristicValue g stop n p x = v p x :=
  ⟨hv.le_heuristicValue hlo, hv.heuristicValue_le hhi,
    heuristicValue_eq_of_frontier_eq hv fun m q z hz =>
      le_antisymm (hhi m q z hz) (hlo m q z hz)⟩

example {g : GameGraph ℕ V} {v : Bool → ℕ → V} (hv : g.IsValue v)
    {stop : StoppingRule ℕ} {n : ℕ} {p : Bool} {x : ℕ}
    (hterminal : ∀ q z, g.successors z = [] → g.score z = v q z)
    (hfrontier : ∀ m q z, HeuristicFrontier g stop n p x m q z → g.successors z = []) :
    heuristicValue g stop n p x = v p x :=
  heuristicValue_eq_of_frontier_terminal hv hterminal hfrontier

#print axioms heuristicTree_neverStop
#print axioms exists_heuristicFrontier_of_pathToLeaf
#print axioms HeuristicFrontier.exists_pathToLeaf
#print axioms leaves_heuristicTree_le_graphTree
#print axioms exists_bestMove_heuristicTree
#print axioms heuristicValue_eq_of_frontier_eq

end Cslib.Algorithms.Lean.AlphaBeta
