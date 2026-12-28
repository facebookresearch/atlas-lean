/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Alpha_Beta_Pruning/TicTacToe.thy` (Archive of Formal Proofs, entry
`Alpha-Beta Pruning`, https://www.isa-afp.org/entries/Alpha_Beta_Pruning.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.BestMove

/-!
# Tic-tac-toe, and the 3×3 game is a draw

Chapter 27 opens with a tic-tac-toe tree and then abstracts away from the positions in it. This
file puts the positions back, following the Archive of Formal Proofs entry that accompanies the
chapter: a position is a list of rows, a square is empty or carries one player's mark, and a player
wins by occupying a whole row, column, or diagonal. The board size isn't fixed in the definitions,
so `start n` is the empty $n \times n$ board and `tree n b pos` expands a position for at most $n$
further plies, with $b$ to move. Leaves carry the `GameOutcome` of
`CSLibExt.Algorithms.Lean.GameTree.BestMove` rather than the source's extended reals, which is what
lets Zermelo's theorem there turn the value of the 3×3 tree into statements about strategies.

The main result is `minimax_tree_start_three`: the full 3×3 game, with the maximizer to move on an
empty board, is worth the draw. "Full" is proved rather than asserted. A move fills exactly one
empty square (`emptyCells_of_mem_nextPositions`), so once the fuel exceeds the number of empty
squares, extra fuel doesn't change the tree at all (`tree_eq_of_emptyCells_lt_of_le`); ten plies
therefore aren't a truncation of the nine-square game, and no leaf in that tree is a horizon leaf
pretending to be a draw. From the value, `start_three_draw_strategies` says each side can ensure a
draw or better for itself and neither side has a winning strategy, and the principal variation
reaches a drawn leaf.

## How the computation is checked

Asking the kernel to evaluate `minimax` on the built tree doesn't work well, for two separate
reasons. The mutual recursion behind `minimax` doesn't reduce in the kernel the way a recursion on
fuel does, and building the whole tree first gives pruning nothing to save on the building
itself. So `alphaBetaSoftFuel` searches
positions directly, by recursion on fuel, making the same window and cutoff decisions as
`alphaBetaSoft` and never building a subtree the window has already ruled out.

That would only be a faster program if its connection to the tree were left informal, so the file
proves the connection at every window, not just the full one:
`alphaBetaSoftFuel_eq_alphaBetaSoft` says the direct search returns exactly what fail-soft search
of `tree n b pos` returns. The 3×3 result is then `decide +kernel` applied to the direct search,
which the kernel checks itself; no `native_decide` is involved, and the tests print the axioms
of the headline results.

Two conventions deserve stating plainly, because both are visible in the definitions:

* Fuel $0$ gives the draw unconditionally, as it does in the source. That's a truncation
  placeholder, not a heuristic evaluation and not a claim about the position, which is why the
  fullness theorem matters before any result is read as a result about the game.
* The tree checks only whether the player who just moved has won. Under legal play the other player
  can't already have a line, since play would have stopped, but the definitions are total: an
  unreachable position with lines for both players is scored as a win for the player who isn't to
  move. Likewise an empty line doesn't count as a win here, where the source's `won` accepts one
  vacuously; that only matters when some line is empty, as on a board with an empty row, and
  the tests pin it. No reachable position of a nonempty square board is affected.

The 4×4 board isn't solved here, and nothing in the file suggests it should be: the source
evaluates it only to a shallow depth, and the tests do the same as an executed check rather than as
a theorem about the game.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.1, Figure 27.1)][nipkow2025functional]
* [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
  `TicTacToe.thy`)][nipkow2024alphabeta]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta.TicTacToe

open Cslib.Algorithms.Lean

/-! ## Positions, moves, and winning lines -/

/-- **A square of the board.** A square is `none` when it's empty, and `some b` when it carries the
mark of player $b$. Throughout, `true` is the maximizer and `false` the minimizer, matching the
`Bool` player of `minimax`, so a tree built with $b$ to move is meant to be evaluated with $b$ to
move as well.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `sq`)][nipkow2024alphabeta]. -/
abbrev Square := Option Bool

/-- **A tic-tac-toe position.** A position is a list of rows of squares, in the Archive entry's
representation. The type doesn't enforce that the rows have a common length, and the definitions
below stay total on ragged input rather than carrying a shape invariant through every statement;
`start n` and the positions reachable from it are the square boards the results are about.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `position`)][nipkow2024alphabeta]. -/
abbrev Position := List (List Square)

/-- **The rows reachable by one move in a row.** For a player $b$, `nextRows b row` lists the rows
obtained by putting $b$'s mark on one empty square of `row`, from left to right, and it's empty
when the row is full. Order matters only to the search, which visits children in the order it's
given them.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `next_rows`)][nipkow2024alphabeta]. -/
def nextRows (b : Bool) : List Square → List (List Square)
  | [] => []
  | none :: row => (some b :: row) :: (nextRows b row).map (none :: ·)
  | some c :: row => (nextRows b row).map (some c :: ·)

/-- **The positions reachable by one move.** For a player $b$, `nextPositions b pos` lists the
positions obtained by putting $b$'s mark on one empty square, in row-major order. It's empty
exactly when the board is full (`nextPositions_eq_nil_iff`), and every position in it has one
fewer empty square than `pos`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `next_poss`)][nipkow2024alphabeta]. -/
def nextPositions (b : Bool) : Position → List Position
  | [] => []
  | row :: rows =>
      (nextRows b row).map (· :: rows) ++ (nextPositions b rows).map (row :: ·)

/-- **A diagonal, starting partway across the board.** `diagonalAt i rows` takes the square at
column $i$ of the first row, column $i + 1$ of the second, and so on, skipping rows too short to
have that column. The offset is what lets the diagonal be a structural recursion on the rows,
which the kernel can reduce; the source's version recurses on the tails of the remaining rows. -/
def diagonalAt : ℕ → Position → List Square
  | _, [] => []
  | i, row :: rows => row[i]?.toList ++ diagonalAt (i + 1) rows

/-- **The main diagonal of a position**, from the first row's first square downwards. -/
def diagonal (pos : Position) : List Square := diagonalAt 0 pos

/-- **Columns, by recursion on fuel.** `columnsFuel n pos` gives the first $n$ columns of `pos`:
the squares at the head of each row that has one, then the columns of the tails. Fuel is needed
because the tails aren't structurally smaller as a list of rows in the sense Lean checks, and
`columns` supplies the width of the longest row. Defining the columns directly, rather than
through a general list transpose, keeps them reducible by the kernel. -/
def columnsFuel : ℕ → Position → List (List Square)
  | 0, _ => []
  | n + 1, pos => pos.filterMap List.head? :: columnsFuel n (pos.map List.tail)

/-- **The columns of a position**, as many as the longest row is wide. On a ragged board a column
simply omits the rows that don't reach it. -/
def columns (pos : Position) : List (List Square) :=
  columnsFuel ((pos.map List.length).foldr max 0) pos

/-- **The lines that can win.** The lines of a position are its rows, its columns, and its two
diagonals, with the second diagonal read off the reversed rows as in the source.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `lines`)][nipkow2024alphabeta]. -/
def lines (pos : Position) : List (List Square) :=
  pos ++ columns pos ++ [diagonal pos, diagonal (pos.map List.reverse)]

/-- **Whether a player occupies a whole line.** `won b pos` is true when some nonempty line of
`pos` consists entirely of $b$'s marks. The nonemptiness test is a deliberate small deviation from
the source, whose `won` is vacuously true of an empty line and therefore of a board with no
squares at all; no reachable position of a nonempty square board is affected.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `won`)][nipkow2024alphabeta]. -/
def won (b : Bool) (pos : Position) : Bool :=
  (lines pos).any fun line => !line.isEmpty && line.all (· == some b)

/-- **The empty $n \times n$ board**, with $n$ rows of $n$ empty squares.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `start`)][nipkow2024alphabeta]. -/
def start (n : ℕ) : Position := List.replicate n (List.replicate n none)

/-- **How many squares are empty.** The empty squares of a position are counted row by row. This is
the measure that says when fuel stops mattering, since a move fills exactly one of them. -/
def emptyCells (pos : Position) : ℕ := (pos.map fun row => row.count none).sum

/-- **One move per empty square of a row.** The number of rows reachable by a move of either player
$b$ in a row is the number of empty squares in that row. -/
theorem length_nextRows (b : Bool) (row : List Square) :
    (nextRows b row).length = row.count none := by
  induction row with
  | nil => rfl
  | cons s row ih =>
      cases s with
      | none => simp [nextRows, ih]
      | some c => simp [nextRows, ih]

/-- **One move per empty square.** The number of positions reachable by one move of either player
is the number of empty squares. -/
theorem length_nextPositions (b : Bool) (pos : Position) :
    (nextPositions b pos).length = emptyCells pos := by
  induction pos with
  | nil => rfl
  | cons row rows ih => simp [nextPositions, emptyCells, length_nextRows, ih ]

/-- **No moves means a full board.** `nextPositions b pos` is empty exactly when `pos` has no
empty square, for either player $b$. -/
theorem nextPositions_eq_nil_iff {b : Bool} {pos : Position} :
    nextPositions b pos = [] ↔ emptyCells pos = 0 := by
  rw [← List.length_eq_zero_iff, length_nextPositions]

/-- **A move in a row fills one square of it.** Every row reachable by a move of $b$ has exactly
one fewer empty square than the row it came from, stated with the successor on the smaller side so
that nothing has to be said about truncated subtraction. -/
theorem count_none_of_mem_nextRows {b : Bool} {row row' : List Square}
    (h : row' ∈ nextRows b row) : row'.count none + 1 = row.count none := by
  induction row generalizing row' with
  | nil => cases h
  | cons s row ih =>
      cases s with
      | none =>
          simp only [nextRows, List.mem_cons, List.mem_map] at h
          rcases h with rfl | ⟨r, hr, rfl⟩
          · simp
          · have := ih hr
            simp
            omega
      | some c =>
          simp only [nextRows, List.mem_map] at h
          obtain ⟨r, hr, rfl⟩ := h
          have := ih hr
          simp
          omega

/-- **A move fills exactly one empty square.** Every position reachable by one move of $b$ from
`pos` has exactly one fewer empty square than `pos`. This is the fact that bounds the length of a
game, and with it the fuel a complete tree needs. -/
theorem emptyCells_of_mem_nextPositions {b : Bool} {pos pos' : Position}
    (h : pos' ∈ nextPositions b pos) : emptyCells pos' + 1 = emptyCells pos := by
  induction pos generalizing pos' with
  | nil => cases h
  | cons row rows ih =>
      simp only [nextPositions, List.mem_append, List.mem_map] at h
      rcases h with ⟨r, hr, rfl⟩ | ⟨p, hp, rfl⟩
      · have hcount := count_none_of_mem_nextRows hr
        simp only [emptyCells, List.map_cons, List.sum_cons]
        omega
      · have hcells := ih hp
        simp only [emptyCells, List.map_cons, List.sum_cons] at *
        omega

/-- **The empty board has $n^2$ empty squares**, written $n \cdot n$. -/
theorem emptyCells_start (n : ℕ) : emptyCells (start n) = n * n := by
  simp [emptyCells, start]

/-- **The empty board has $n$ rows.** -/
theorem length_start (n : ℕ) : (start n).length = n := by simp [start]

/-! ## The game tree, and when the fuel is enough -/

/-- **The tic-tac-toe tree up to a given fuel.** With fuel $0$ the tree is a drawn leaf, whatever
the position: a truncation placeholder, as in the source, and not an evaluation of the position.
With fuel to spare and $b$ to move, a position where the player who just moved occupies a line is
a leaf won by that player, a full board is a drawn leaf, and any other position is an inner node
whose children are the trees of the reachable positions, with the other player to move and one less
fuel. Outcomes are `GameOutcome`, where the source uses extended reals with the draw at $0$.

Because the horizon leaf is a draw, a shallow tree can be worth the draw for the uninteresting
reason that the search stopped. `tree_eq_of_emptyCells_lt_of_le` separates that case from a
complete tree. Derived here, in this form.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `tree`)][nipkow2024alphabeta]. -/
def tree : ℕ → Bool → Position → GameTree GameOutcome
  | 0, _, _ => .leaf GameOutcome.draw
  | n + 1, b, pos =>
      if won (!b) pos then .leaf (if b then GameOutcome.minWin else GameOutcome.maxWin)
      else
        match nextPositions b pos with
        | [] => .leaf GameOutcome.draw
        | poss => .node (poss.map (tree n (!b)))

/-- **Fuel $0$ truncates to a draw**, at every position and for either player. -/
@[simp] theorem tree_zero (b : Bool) (pos : Position) :
    tree 0 b pos = .leaf GameOutcome.draw := rfl

/-- **A won position is a leaf for the player who just moved.** If the opponent of $b$ occupies a
line, then `tree (n + 1) b pos` is a leaf worth the minimizer's win when $b$ is the maximizer, and
the maximizer's win otherwise. -/
theorem tree_succ_of_won (n : ℕ) {b : Bool} {pos : Position} (h : won (!b) pos = true) :
    tree (n + 1) b pos =
      .leaf (if b then GameOutcome.minWin else GameOutcome.maxWin) := by
  simp [tree, h]

/-- **A tic-tac-toe tree has no empty inner nodes**, at any fuel, for either player, and at any
position, since a full board becomes a leaf. Completed play and principal variations are therefore
available without a side condition. -/
theorem tree_noEmptyNodes (n : ℕ) (b : Bool) (pos : Position) :
    (tree n b pos).NoEmptyNodes := by
  induction n generalizing b pos with
  | zero => trivial
  | succ n ih =>
      by_cases h : won (!b) pos = true
      · rw [tree_succ_of_won n h]
        trivial
      · cases hposs : nextPositions b pos with
        | nil =>
            have : tree (n + 1) b pos = .leaf GameOutcome.draw := by simp [tree, h, hposs]
            rw [this]
            trivial
        | cons p poss =>
            have htree : tree (n + 1) b pos = .node ((p :: poss).map (tree n (!b))) := by
              simp [tree, h, hposs]
            rw [htree]
            refine ⟨by simp, GameTree.noEmptyNodesList_iff.mpr ?_⟩
            intro t ht
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
            exact ih _ _

/-- **Extra fuel doesn't change a tree that already finishes every line.** If a position has fewer
empty squares than $n$, then `tree (n + 1) b pos` and `tree n b pos` are the same tree. The strict
inequality is the honest one: a win has to be noticed by the ply after the move that completed the
line, and fuel $0$ notices nothing. -/
theorem tree_succ_eq_of_emptyCells_lt {n : ℕ} {b : Bool} {pos : Position}
    (h : emptyCells pos < n) : tree (n + 1) b pos = tree n b pos := by
  induction n generalizing b pos with
  | zero => omega
  | succ n ih =>
      by_cases hwon : won (!b) pos = true
      · simp [tree, hwon]
      · cases hposs : nextPositions b pos with
        | nil => simp [tree, hwon, hposs]
        | cons p poss =>
            have h₁ : tree (n + 1 + 1) b pos = .node ((p :: poss).map (tree (n + 1) (!b))) := by
              simp [tree, hwon, hposs]
            have h₂ : tree (n + 1) b pos = .node ((p :: poss).map (tree n (!b))) := by
              simp [tree, hwon, hposs]
            rw [h₁, h₂]
            congr 1
            apply List.map_congr_left
            intro q hq
            apply ih
            have hmem : q ∈ nextPositions b pos := by rw [hposs]; exact hq
            have hcells := emptyCells_of_mem_nextPositions hmem
            omega

/-- **Once the fuel is enough, more fuel gives the same tree.** If `pos` has fewer empty squares
than $n$ and $n \le m$, then `tree m b pos` is `tree n b pos`. So a complete tree isn't one member
of a family of ever deeper approximations; the construction has genuinely stopped changing, and
every leaf in it is a terminal position of the game. -/
theorem tree_eq_of_emptyCells_lt_of_le {n m : ℕ} {b : Bool} {pos : Position}
    (h : emptyCells pos < n) (hnm : n ≤ m) : tree m b pos = tree n b pos := by
  induction hnm with
  | refl => rfl
  | step hnm ih =>
      rw [tree_succ_eq_of_emptyCells_lt (h.trans_le hnm), ih]

/-- **$n^2 + 1$ plies finish the empty $n \times n$ board.** Any fuel from $n \cdot n + 1$ upwards
gives the same tree from `start n`, for either player to move. For the 3×3 board that's the ten
plies the source uses, now with a reason attached. -/
theorem tree_start_eq_of_le {n m : ℕ} {b : Bool} (h : n * n + 1 ≤ m) :
    tree m b (start n) = tree (n * n + 1) b (start n) :=
  tree_eq_of_emptyCells_lt_of_le (by rw [emptyCells_start]; omega) h

/-! ## Searching positions directly -/

/-- **The fail-soft scan of reachable positions.** Given a child search taking a window and a
position, this scans positions in order for player $b$, with window $[a, bb]$ and accumulator $m$,
making exactly the decisions `alphaBetaSoftList` makes on the corresponding trees: the maximizer
searches each child with window $[\max(m, a), bb]$, raises $m$, and stops as soon as $bb \le m$,
and the minimizer is the dual. Taking the child search as a parameter keeps the scan structural in
the list of positions, which is what lets the kernel reduce the whole search by recursion on fuel.
Derived here. -/
def alphaBetaSoftFuelList
    (child : GameOutcome → GameOutcome → Position → GameOutcome) :
    Bool → GameOutcome → GameOutcome → GameOutcome → List Position → GameOutcome
  | _, _, _, m, [] => m
  | true, a, bb, m, pos :: poss =>
      let m' := max m (child (max m a) bb pos)
      if bb ≤ m' then m' else alphaBetaSoftFuelList child true a bb m' poss
  | false, a, bb, m, pos :: poss =>
      let m' := min m (child a (min m bb) pos)
      if m' ≤ a then m' else alphaBetaSoftFuelList child false a bb m' poss

/-- **Fail-soft alpha-beta search of tic-tac-toe positions, by fuel.** This is `tree` and
`alphaBetaSoft` fused into one recursion on fuel: a won position and a full board score at once,
fuel $0$ gives the same truncation draw the tree gives, and any other position scans the reachable
positions with the window the earlier siblings left. A subtree the window rules out is therefore
never built and never has its positions generated, which is the entire practical difference from
searching `tree n b pos`, and `alphaBetaSoftFuel_eq_alphaBetaSoft` says the value returned is
nevertheless the same at every window. No cost is counted here; the `TimeM` cost of the tree search
is where leaf counts live. Derived here. -/
def alphaBetaSoftFuel : ℕ → Bool → GameOutcome → GameOutcome → Position → GameOutcome
  | 0, _, _, _, _ => GameOutcome.draw
  | n + 1, b, a, bb, pos =>
      if won (!b) pos then if b then GameOutcome.minWin else GameOutcome.maxWin
      else
        match nextPositions b pos with
        | [] => GameOutcome.draw
        | poss => alphaBetaSoftFuelList (alphaBetaSoftFuel n (!b)) b a bb (if b then ⊥ else ⊤) poss

private theorem alphaBetaSoftFuelList_eq {child : GameOutcome → GameOutcome → Position →
      GameOutcome} {n : ℕ} {b : Bool}
    (hchild : ∀ a bb pos, child a bb pos = (alphaBetaSoft (!b) a bb (tree n (!b) pos)).ret)
    (a bb m : GameOutcome) (poss : List Position) :
    alphaBetaSoftFuelList child b a bb m poss =
      (alphaBetaSoftList b a bb m (poss.map (tree n (!b)))).ret := by
  induction poss generalizing m with
  | nil => cases b <;> simp [alphaBetaSoftFuelList, alphaBetaSoftList]
  | cons pos poss ih =>
      cases b <;>
        simp only [alphaBetaSoftFuelList, List.map_cons, alphaBetaSoftList, TimeM.ret_bind,
          Bool.not_true, Bool.not_false, hchild] <;>
        split_ifs <;> simp [ih]

/-- **The direct search returns what searching the tree returns, at every window.** For every
fuel $n$, player $b$, window $[a, bb]$, and position, `alphaBetaSoftFuel n b a bb pos` equals the
result of `alphaBetaSoft b a bb (tree n b pos)`. Crossed and single-point windows are included,
since the two programs make the same decisions rather than merely agreeing where both are exact.
This is the theorem that licenses checking a game by running the direct search in the kernel. -/
theorem alphaBetaSoftFuel_eq_alphaBetaSoft (n : ℕ) (b : Bool) (a bb : GameOutcome)
    (pos : Position) :
    alphaBetaSoftFuel n b a bb pos = (alphaBetaSoft b a bb (tree n b pos)).ret := by
  induction n generalizing b a bb pos with
  | zero => simp [alphaBetaSoftFuel, alphaBetaSoft]
  | succ n ih =>
      by_cases h : won (!b) pos = true
      · simp [alphaBetaSoftFuel, tree, h, alphaBetaSoft]
      · cases hposs : nextPositions b pos with
        | nil => simp [alphaBetaSoftFuel, tree, h, hposs, alphaBetaSoft]
        | cons p poss =>
            cases b with
            | false =>
                simp only [Bool.not_false] at h
                simp only [alphaBetaSoftFuel, tree, hposs, Bool.not_false]
                rw [ite_eq_right h, ite_eq_right h]
                simp only [alphaBetaSoft, ↓reduceIte, Bool.false_eq_true]
                exact alphaBetaSoftFuelList_eq (b := false) (fun a bb pos => ih true a bb pos)
                  a bb _ (p :: poss)
            | true =>
                simp only [Bool.not_true] at h
                simp only [alphaBetaSoftFuel, tree, hposs, Bool.not_true]
                rw [ite_eq_right h, ite_eq_right h]
                simp only [alphaBetaSoft, ↓reduceIte]
                exact alphaBetaSoftFuelList_eq (b := true) (fun a bb pos => ih false a bb pos)
                  a bb _ (p :: poss)

/-- **Full-window direct search gives the minimax value of the tree.** For every fuel, player, and
position, `alphaBetaSoftFuel n b ⊥ ⊤ pos` is `minimax b (tree n b pos)`. The small boards and the
3×3 draw below are all this theorem composed with a kernel computation of the left-hand side. -/
theorem alphaBetaSoftFuel_bot_top (n : ℕ) (b : Bool) (pos : Position) :
    alphaBetaSoftFuel n b ⊥ ⊤ pos = minimax b (tree n b pos) := by
  rw [alphaBetaSoftFuel_eq_alphaBetaSoft, alphaBetaSoft_bot_top]

/-! ## The small boards, and 3×3 -/

/-- **The 1×1 game is won by the player who moves first**, here the maximizer: there's one square,
and occupying it completes every line there is. Two plies of fuel finish the board.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `maxmin (tree 2 True (start 1))`)][nipkow2024alphabeta]. -/
theorem minimax_tree_start_one :
    minimax true (tree 2 true (start 1)) = GameOutcome.maxWin := by
  rw [← alphaBetaSoftFuel_bot_top]
  decide +kernel

/-- **The 2×2 game is won by the player who moves first.** Every pair of squares on a 2×2 board
lies on a common line, so the maximizer's second move completes one whatever the minimizer did.
Five plies finish the board, by `tree_start_eq_of_le`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `maxmin (tree 5 True (start 2))`)][nipkow2024alphabeta]. -/
theorem minimax_tree_start_two :
    minimax true (tree 5 true (start 2)) = GameOutcome.maxWin := by
  rw [← alphaBetaSoftFuel_bot_top]
  decide +kernel

/-- **Tic-tac-toe is a draw.** The complete 3×3 game, with the maximizer to move on an empty board,
is worth `GameOutcome.draw`. Ten plies are complete rather than generous: the board has nine
squares, one more ply lets the tree notice a line completed by the last move, and
`tree_start_eq_of_le` says any greater fuel gives the identical tree, so no horizon leaf contributes
to this value.

The proof runs the position-direct fail-soft search in the kernel and transports the answer along
`alphaBetaSoftFuel_bot_top`. The source instead evaluates `maxmin` and `ab_max` on `tree 10
True (start 3)` by `eval`, and its comment reports no noticeable speedup from alpha-beta at
this size; it doesn't say why, and this file doesn't guess.

Source: [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
`TicTacToe.thy`, `maxmin (tree 10 True (start 3))`)][nipkow2024alphabeta]. -/
theorem minimax_tree_start_three :
    minimax true (tree 10 true (start 3)) = GameOutcome.draw := by
  rw [← alphaBetaSoftFuel_bot_top]
  decide +kernel

/-- **Each side can ensure at least a draw in tic-tac-toe, and neither can force a win.** For the
complete 3×3 tree with the maximizer to move, the maximizer has a strategy ensuring a draw or
better, the minimizer has a strategy ensuring a draw or better from the other side, no maximizing
strategy wins, and no minimizing strategy wins. These are strategies against every opponent,
history-dependent ones included, in the sense of `MaxForces` and `MinForces`; the witnesses are the
strategies the fail-soft search extracts, through Zermelo's theorem. -/
theorem start_three_draw_strategies :
    (∃ σ, MaxForces true (tree 10 true (start 3)) (fun x => GameOutcome.draw ≤ x) σ) ∧
      (∃ τ, MinForces true (tree 10 true (start 3)) (fun x => x ≤ GameOutcome.draw) τ) ∧
      (¬∃ σ, MaxWinningStrategy true (tree 10 true (start 3)) σ) ∧
      ¬∃ τ, MinWinningStrategy true (tree 10 true (start 3)) τ := by
  rcases zermelo (p := true) (tree_noEmptyNodes 10 true (start 3)) with
    ⟨h, -, -⟩ | ⟨-, hσ, hτ, h₁, h₂⟩ | ⟨h, -, -⟩
  · rw [minimax_tree_start_three] at h
    exact absurd h (by decide)
  · exact ⟨hσ, hτ, h₁, h₂⟩
  · rw [minimax_tree_start_three] at h
    exact absurd h (by decide)

/-- **Optimal play by both sides of tic-tac-toe really draws.** The principal variation of the
complete 3×3 tree, taking the earliest move whenever several are equally good, is a path to a drawn
leaf. This is the exact-play companion to the one-sided guarantees in
`start_three_draw_strategies`. -/
theorem principalVariation_tree_start_three :
    PathToLeaf (tree 10 true (start 3))
      (principalVariation true (tree 10 true (start 3))) GameOutcome.draw :=
  principalVariation_draw (tree_noEmptyNodes 10 true (start 3)) minimax_tree_start_three

end Cslib.Algorithms.Lean.AlphaBeta.TicTacToe
