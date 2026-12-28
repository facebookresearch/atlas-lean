/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.TicTacToe
public meta import CSLibExt.Algorithms.Lean.GameTree.TicTacToe

/-!
# Tic-tac-toe tests

The 3×3 draw itself is a theorem proved in the kernel, so these tests don't recompute it; they
spend their time on the parts a single headline value can't pin down. The main routine compares the
position-direct fail-soft search against fail-soft search of the built tree at every one of the
nine windows over the three outcomes, crossed and single-point windows included, at several fuels
and for both players, over every position reachable in a few plies from the 2×2 and 3×3 starts. It
also checks the move generator there: one move per empty square, and one fewer empty square after
each.

Named fixtures cover each kind of winning line, a win in one, a full drawn board, a position where
the player who just moved has already won, the degenerate boards where this file departs from the
source's vacuous win, and the truncation placeholder at fuel $0$. A shallow 4×4 search is checked
as an executed value only, since a horizon draw says nothing about that game.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta.TicTacToe

open Cslib.Algorithms.Lean

/-- The maximizer's mark. -/
private meta def X : Square := some true

/-- The minimizer's mark. -/
private meta def O : Square := some false

/-- An empty square. -/
private meta def E : Square := none

/-- Positions reachable within a few plies, the starting position included. Play doesn't stop at a
win here, which is deliberate: the definitions are total, and unreachable positions should still
behave as documented. -/
private meta def reachable : ℕ → Bool → Position → List Position
  | 0, _, pos => [pos]
  | n + 1, b, pos => pos :: (nextPositions b pos).flatMap (reachable n (!b))

/-- Check the move generator and the fused search at one position. -/
private meta def check (label : String) (pos : Position) (fuels : List ℕ) : IO Unit := do
  for b in [true, false] do
    let poss := nextPositions b pos
    unless poss.length == emptyCells pos &&
        poss.all (fun q => emptyCells q + 1 == emptyCells pos) do
      throw (IO.userError s!"{label}: {poss.length} moves for {emptyCells pos} empty squares")
    for n in fuels do
      unless decide (tree n b pos).NoEmptyNodes do
        throw (IO.userError s!"{label}: an empty inner node at fuel {n}")
      for a in [GameOutcome.minWin, GameOutcome.draw, GameOutcome.maxWin] do
        for bb in [GameOutcome.minWin, GameOutcome.draw, GameOutcome.maxWin] do
          unless alphaBetaSoftFuel n b a bb pos == (alphaBetaSoft b a bb (tree n b pos)).ret do
            throw (IO.userError s!"{label}: fuel {n}, player {b}, window [{a}, {bb}]: direct \
              {alphaBetaSoftFuel n b a bb pos}, tree {(alphaBetaSoft b a bb (tree n b pos)).ret}")
      unless alphaBetaSoftFuel n b ⊥ ⊤ pos == minimax b (tree n b pos) do
        throw (IO.userError s!"{label}: the full window isn't the minimax value at fuel {n}")

-- Each kind of line wins, and only for the player occupying it.
#eval do
  let boards : List (String × Position) :=
    [("row", [[X, X, X], [O, O, E], [E, E, E]]),
      ("column", [[X, O, E], [X, O, E], [X, E, E]]),
      ("diagonal", [[X, O, E], [O, X, E], [E, E, X]]),
      ("anti-diagonal", [[E, O, X], [O, X, E], [X, E, E]])]
  for (label, pos) in boards do
    unless won true pos && !won false pos do
      throw (IO.userError s!"{label}: won true = {won true pos}, won false = {won false pos}")
    check label pos [0, 1, 2, 3]
  unless (lines (start 3)).length == 8 && !won true (start 3) && !won false (start 3) do
    throw (IO.userError s!"the empty 3x3 board has {(lines (start 3)).length} lines")
  IO.println "lines: rows, columns, and both diagonals win; the empty board has eight lines"

-- Degenerate and unreachable positions behave as the definitions say, not as the source's vacuous
-- empty line would have them.
#eval do
  unless !won true [] && !won true [[]] && !won true [[], [E]] &&
      emptyCells [] == 0 && nextPositions true [] == [] do
    throw (IO.userError "a board with no squares counts as won")
  let both : Position := [[X, X, X], [O, O, O], [E, E, E]]
  unless won true both && won false both &&
      minimax true (tree 1 true both) == GameOutcome.minWin &&
      minimax false (tree 1 false both) == GameOutcome.maxWin do
    throw (IO.userError "both lines: the player who just moved doesn't get the win")
  let ragged : Position := [[X, X], [O], [E, E, E, E]]
  check "ragged" ragged [0, 1, 2, 3]
  check "no squares" [] [0, 1, 3]
  IO.println "boundaries: no vacuous wins, both-lines goes to the mover, ragged boards still work"

#eval do
  -- A win in one, and the same position one ply short of seeing it.
  let winning : Position := [[X, X, E], [O, O, E], [E, E, E]]
  unless minimax true (tree 2 true winning) == GameOutcome.maxWin &&
      minimax true (tree 1 true winning) == GameOutcome.draw &&
      minimax true (tree 0 true winning) == GameOutcome.draw do
    throw (IO.userError s!"win in one: {minimax true (tree 2 true winning)} at fuel 2, \
      {minimax true (tree 1 true winning)} at fuel 1")
  let drawn : Position := [[X, O, X], [X, O, O], [O, X, X]]
  unless !won true drawn && !won false drawn && emptyCells drawn == 0 &&
      minimax true (tree 3 true drawn) == GameOutcome.draw do
    throw (IO.userError "the full board isn't a draw")
  let lost : Position := [[O, O, O], [X, X, E], [E, E, E]]
  unless minimax true (tree 4 true lost) == GameOutcome.minWin &&
      minimax true (tree 0 true lost) == GameOutcome.draw do
    throw (IO.userError "a decided position: fuel 0 still has to truncate to the draw")
  check "winning" winning [0, 1, 2, 3, 4]
  check "drawn" drawn [0, 1, 2]
  check "lost" lost [0, 1, 2, 3]
  IO.println "fixtures: a win in one needs the ply that notices it, a full board draws, and \
    fuel 0 truncates even a decided game"

-- Move order is row-major, which is what the search prunes against.
#eval do
  unless nextPositions true (start 2) ==
      [[[X, E], [E, E]], [[E, X], [E, E]], [[E, E], [X, E]], [[E, E], [E, X]]] &&
      emptyCells (start 3) == 9 && emptyCells (start 4) == 16 &&
      (nextPositions false (start 3)).length == 9 do
    throw (IO.userError "moves aren't row-major, or the empty boards have the wrong size")
  IO.println "moves: row-major, one per empty square"

#eval do
  let small := (reachable 4 true (start 2)).dedup
  for pos in small do
    check "2x2 reachable" pos [0, 1, 2, 3, 5]
  let medium := (reachable 2 true (start 3)).dedup
  for pos in medium do
    check "3x3 reachable" pos [0, 1, 2, 3]
  IO.println s!"{small.length} reachable 2x2 and {medium.length} reachable 3x3 positions: the \
    direct search matches the tree search at all nine windows, both players, every fuel tried"

-- The solved boards, and a shallow 4×4 search that isn't a result about that game. Seven plies of
-- a sixteen-square board end in horizon draws wherever nobody has won yet, exactly as in the
-- source, so this is an executed check rather than a theorem.
#eval do
  unless alphaBetaSoftFuel 2 true ⊥ ⊤ (start 1) == GameOutcome.maxWin &&
      alphaBetaSoftFuel 5 true ⊥ ⊤ (start 2) == GameOutcome.maxWin &&
      alphaBetaSoftFuel 5 false ⊥ ⊤ (start 2) == GameOutcome.minWin &&
      alphaBetaSoftFuel 7 true ⊥ ⊤ (start 4) == GameOutcome.draw do
    throw (IO.userError s!"small boards: {alphaBetaSoftFuel 5 true ⊥ ⊤ (start 2)}, \
      4x4 at fuel 7: {alphaBetaSoftFuel 7 true ⊥ ⊤ (start 4)}")
  IO.println "boards: 1x1 and 2x2 go to the first player, 4x4 at seven plies is a horizon draw"

/-! Closed checks -/

example {n m : ℕ} {b : Bool} (h : n * n + 1 ≤ m) :
    tree m b (start n) = tree (n * n + 1) b (start n) :=
  tree_start_eq_of_le h

example (n : ℕ) (b : Bool) (a bb : GameOutcome) (pos : Position) :
    alphaBetaSoftFuel n b a bb pos = (alphaBetaSoft b a bb (tree n b pos)).ret ∧
      (tree n b pos).NoEmptyNodes :=
  ⟨alphaBetaSoftFuel_eq_alphaBetaSoft n b a bb pos, tree_noEmptyNodes n b pos⟩

/-- The 3×3 game, with the strategies Zermelo's theorem gives for it. -/
example :
    minimax true (tree 10 true (start 3)) = GameOutcome.draw ∧
      (∃ σ, MaxForces true (tree 10 true (start 3)) (fun x => GameOutcome.draw ≤ x) σ) ∧
      (∃ τ, MinForces true (tree 10 true (start 3)) (fun x => x ≤ GameOutcome.draw) τ) ∧
      (¬∃ σ, MaxWinningStrategy true (tree 10 true (start 3)) σ) ∧
      ¬∃ τ, MinWinningStrategy true (tree 10 true (start 3)) τ :=
  ⟨minimax_tree_start_three, start_three_draw_strategies⟩

example :
    minimax true (tree 2 true (start 1)) = GameOutcome.maxWin ∧
      minimax true (tree 5 true (start 2)) = GameOutcome.maxWin :=
  ⟨minimax_tree_start_one, minimax_tree_start_two⟩

#print axioms minimax_tree_start_three
#print axioms start_three_draw_strategies
#print axioms principalVariation_tree_start_three
#print axioms alphaBetaSoftFuel_eq_alphaBetaSoft
#print axioms tree_start_eq_of_le

end Cslib.Algorithms.Lean.AlphaBeta.TicTacToe
