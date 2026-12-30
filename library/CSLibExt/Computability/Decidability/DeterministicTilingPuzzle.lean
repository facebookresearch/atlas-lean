/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Finite.Defs

/-!
# Deterministic tiling puzzles

A deterministic tiling puzzle `⟨T, R, E, ok⟩` has a finite type of tiles `T`, a tiling function
`R : T → T → T → T → T` and two distinct tiles `E` and `ok`. It fills the grid `ℕ × ℕ` with a
unique tiling `G*`: the tile `E` along the bottom row and the leftmost column, and every other
tile given by `R` from the tile to its left and the three tiles below it. The puzzle is solvable
when the tile `ok` occurs in its tiling.

## Main definitions

* `Cslib.Decidability.DeterministicTilingPuzzle`: the puzzles.
* `Cslib.Decidability.DeterministicTilingPuzzle.tiling`: the tiling `G*` of a puzzle.
* `Cslib.Decidability.DeterministicTilingPuzzle.Solvable`: solvability.

## Main results

* `tiling_zero_left`, `tiling_zero_bottom` and `tiling_succ_succ`: the tiling follows the rules.
* `eq_tiling`: it is the only map from `ℕ × ℕ` to the tiles that follows them.
* `solvable_iff`: solvability unfolded.

## References

* A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
  intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016),
  doi:10.2168/LMCS-12(4:11)2016, read as arXiv:1610.02675v3: Section 3.1 and Figure 2
  (pp. 7–8).
-/

public section

namespace Cslib.Decidability

/-- **Deterministic tiling puzzles.** A deterministic tiling puzzle `G = ⟨T, R, E, ok⟩` consists
of a finite type `T` of tiles, a tiling function `R : T → T → T → T → T` and two distinct tiles
`E` and `ok` of `T`. Its tiling, `DeterministicTilingPuzzle.tiling`, places `E` along the bottom
row and the leftmost column of `ℕ × ℕ`, and fills each remaining position by `R`, from the tile to
its left and the three tiles below it.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7). -/
structure DeterministicTilingPuzzle (T : Type*) [Finite T] where
  /-- The tiling function `R`. Its arguments are the tile to the left of the new position and the
  three tiles below it: below to the left, directly below and below to the right. -/
  rule : T → T → T → T → T
  /-- The tile `E` of the bottom row and the leftmost column. -/
  edge : T
  /-- The tile `ok`, whose occurrence in the tiling makes the puzzle solvable. -/
  ok : T
  /-- The tiles `E` and `ok` are distinct. -/
  edge_ne_ok : edge ≠ ok

namespace DeterministicTilingPuzzle

variable {T : Type*} [Finite T] (G : DeterministicTilingPuzzle T)

-- The row above a row `below` of the grid, as a map from the columns to the tiles.
private def rowAbove (below : ℕ → T) : ℕ → T
  | 0 => G.edge
  | m + 1 => G.rule (rowAbove below m) (below m) (below (m + 1)) (below (m + 2))

-- The rows of the grid, from the bottom one.
private def rows : ℕ → ℕ → T
  | 0 => fun _ ↦ G.edge
  | n + 1 => G.rowAbove (rows n)

/-- **The tiling of a deterministic tiling puzzle.** For a deterministic tiling puzzle
`G = ⟨T, R, E, ok⟩`, the tiling `G* : ℕ → ℕ → T`, with `G* m n` the tile in column `m` and row
`n`, has `G* m n = E` when `m = 0` or `n = 0`, and

  `G* (m + 1) (n + 1) = R (G* m (n + 1)) (G* m n) (G* (m + 1) n) (G* (m + 2) n)`

for all `m` and `n`: the tile `E` lies along the bottom row and the leftmost column, and every other
tile is given by `R` from the tile to its left and the three tiles below it. These rules determine
the tiling (`DeterministicTilingPuzzle.eq_tiling`).

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 and
Figure 2 (pp. 7–8). -/
def tiling (m n : ℕ) : T :=
  G.rows n m

/-- **The leftmost column of the tiling.** The tiling of a deterministic tiling puzzle has the tile
`E` at every position of the leftmost column.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7). -/
theorem tiling_zero_left (n : ℕ) : G.tiling 0 n = G.edge := by
  cases n <;> rfl

/-- **The bottom row of the tiling.** The tiling of a deterministic tiling puzzle has the tile `E`
at every position of the bottom row.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7). -/
theorem tiling_zero_bottom (m : ℕ) : G.tiling m 0 = G.edge := by
  rfl

/-- **The tiling rule.** In the tiling `G*` of a deterministic tiling puzzle `G = ⟨T, R, E, ok⟩`,
the tile in column `m + 1` and row `n + 1` is
`R (G* m (n + 1)) (G* m n) (G* (m + 1) n) (G* (m + 2) n)`: the value of `R` at the tile to its left
and the three tiles below it.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 and
Figure 2 (pp. 7–8). -/
theorem tiling_succ_succ (m n : ℕ) :
    G.tiling (m + 1) (n + 1) =
      G.rule (G.tiling m (n + 1)) (G.tiling m n) (G.tiling (m + 1) n) (G.tiling (m + 2) n) := by
  rfl

/-- **The rules determine the tiling.** Let `G = ⟨T, R, E, ok⟩` be a deterministic tiling puzzle
and `f : ℕ → ℕ → T` a map with `f m n = E` when `m = 0` or `n = 0`, and

  `f (m + 1) (n + 1) = R (f m (n + 1)) (f m n) (f (m + 1) n) (f (m + 2) n)`

for all `m` and `n`. Then `f` is the tiling of `G`.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7),
which says that the puzzle defines a unique tiling. -/
theorem eq_tiling {f : ℕ → ℕ → T} (hleft : ∀ n, f 0 n = G.edge)
    (hbottom : ∀ m, f m 0 = G.edge)
    (hrule : ∀ m n, f (m + 1) (n + 1) = G.rule (f m (n + 1)) (f m n) (f (m + 1) n) (f (m + 2) n)) :
    f = G.tiling := by
  have hrow : ∀ n m, f m n = G.tiling m n := by
    intro n
    induction n with
    | zero => intro m; rw [hbottom, tiling_zero_bottom]
    | succ n ihn =>
      intro m
      induction m with
      | zero => rw [hleft, tiling_zero_left]
      | succ m ihm => rw [hrule, tiling_succ_succ, ihm, ihn, ihn, ihn]
  funext m n
  exact hrow n m

/-- **Solvable deterministic tiling puzzles.** A deterministic tiling puzzle `G = ⟨T, R, E, ok⟩`
is solvable when some position of its tiling `G*` holds the tile `ok`: there are `m` and `n` with
`G* m n = ok`.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7). -/
def Solvable : Prop :=
  ∃ m n, G.tiling m n = G.ok

/-- **Solvability unfolded.** A deterministic tiling puzzle `G = ⟨T, R, E, ok⟩` is solvable exactly
when there are `m` and `n` with `G* m n = ok`, where `G*` is its tiling.

Source: A. Schubert, P. Urzyczyn and K. Zdanowski, *On the Mints hierarchy in first-order
intuitionistic logic*, Logical Methods in Computer Science 12(4:11) (2016), Section 3.1 (p. 7). -/
theorem solvable_iff : G.Solvable ↔ ∃ m n, G.tiling m n = G.ok := by
  rfl

end DeterministicTilingPuzzle

end Cslib.Decidability
