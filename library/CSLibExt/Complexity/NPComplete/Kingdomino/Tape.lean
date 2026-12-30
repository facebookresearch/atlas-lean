/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Play

/-!
# From three-coloring to a fixed KINGDOMINO sequence

The three bridges of a vertex selector stand for the three possible colors. An inaccessible
output chooses the vertex color. Each edge tests that its endpoints do not choose the same
color. All tests use separate intermediate colors, so one endpoint cannot enable the other
in a later test. Odd colors each carry one crown per cell and even colors carry none.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

/-- A tile specified by its two colors. -/
def tile (x y : ℕ) : Domino := ((x, x % 2), (y, y % 2))

/-- Four fresh pairs occupy the four directions from the tower. Color zero starts the rail. -/
def start := [tile 1 0, tile 3 2, tile 5 4, tile 7 6]

/-- The lower hub, with eight cells. -/
def lower (i : ℕ) := 10000 * i + 11
/-- The upper hub, with three cells. -/
def upper (i : ℕ) := 10000 * i + 13
/-- Bridge `k` in selector `i` (`k < 3`). -/
def bar (i k : ℕ) := 10000 * i + 15 + 2 * k
/-- Signal color at stage `h ≤ 401` of port `k < 3` of selector `i`. -/
def wire (i k h : ℕ) := 10000 * i + 20 + 820 * k + 2 * h
/-- Private contact for side `s < 2` of test `k < 3` on edge `j`. -/
def contact (j k s : ℕ) := 10000 * j + 3000 + 4 * k + 2 * s
/-- The unique crown awarded for test `k < 3` on edge `j`. -/
def prize (j k : ℕ) := 10000 * j + 3015 + 2 * k

/-- The thirteen tiles of one selector. The three final groups attach each bridge to both
hubs and start each output. -/
def core (i : ℕ) : List Domino :=
  [tile 0 (lower i), tile 0 (lower i), tile 0 (lower i), tile (lower i) (lower i),
    tile (lower i) (bar i 0), tile (lower i) (bar i 1), tile (lower i) (bar i 2),
    tile (bar i 0) (wire i 0 0), tile (bar i 1) (wire i 1 0), tile (bar i 2) (wire i 2 0),
    tile (upper i) (bar i 0), tile (upper i) (bar i 1), tile (upper i) (bar i 2)]

/-- The 401 tiles pairing consecutive wire colors from stage 0 through stage 401 of port `k`
of selector `i`, in increasing order. -/
def chain (i k : ℕ) := (List.range 401).map fun h => tile (wire i k h) (wire i k (h + 1))

/-- Extend the common rail by twelve cells, then build a selector and its three outputs. -/
def block (i : ℕ) := List.replicate 6 (tile 0 0) ++ core i ++
  (chain i 0 ++ chain i 1 ++ chain i 2)

/-- Two tiles: a pair of terminal cells of port `k` at vertex `i`, then a terminal cell
paired with a cell of color `x`. -/
def tap (i x k : ℕ) := [tile (wire i k 401) (wire i k 401), tile (wire i k 401) x]

/-- Six tiles for port `k` of edge `j`: the two-tile taps at `u` and `v` using contacts 0
and 1 respectively, a tile pairing the contacts, then the prize paired with contact 0. -/
def test (j u v k : ℕ) :=
  tap u (contact j k 0) k ++ tap v (contact j k 1) k ++
    [tile (contact j k 0) (contact j k 1), tile (prize j k) (contact j k 0)]

/-- One test per possible common color. -/
def checks (ej : (ℕ × ℕ) × ℕ) :=
  test ej.2 ej.1.1 ej.1.2 0 ++ test ej.2 ej.1.1 ej.1.2 1 ++ test ej.2 ej.1.1 ej.1.2 2

/-- The domino sequence depends only on the graph and a padded vertex count. -/
def tape (n : ℕ) (es : List (ℕ × ℕ)) :=
  start ++ (List.range n).flatMap block ++ es.zipIdx.flatMap checks

/-- The target requires the full score of the inventory. -/
def instanceOf (n : ℕ) (es : List (ℕ × ℕ)) : KingdominoInstance :=
  (tape n es, ceilingScore (stock (tape n es)))

private theorem tagged_of_tiles {τ : List Domino} (h : ∀ d ∈ τ, ∃ x y, d = tile x y) :
    Tagged (stock τ) := by
  intro c hc
  obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨x, y, rfl⟩ := h d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- Every tile has exactly the crowns specified by the color parity. -/
theorem tagged_tape (n : ℕ) (es : List (ℕ × ℕ)) : Tagged (stock (tape n es)) := by
  apply tagged_of_tiles
  have fixed (x y : ℕ) : ∃ a b, tile x y = tile a b := ⟨x, y, rfl⟩
  have wire_tiles (i k : ℕ) : ∀ d ∈ chain i k, ∃ x y, d = tile x y := by
    intro d hd
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp hd
    exact fixed _ _
  simp only [tape, List.forall_mem_append, start, List.forall_mem_cons, fixed,
    List.not_mem_nil, false_implies, forall_const, and_self, true_and, List.mem_flatMap,
    forall_exists_index, and_imp]
  constructor
  · intro d i _ h
    have hh : ∀ e ∈ block i, ∃ x y, e = tile x y := by
      rw [block, List.forall_mem_append]
      refine ⟨by simp [core, fixed, List.replicate_succ], ?_⟩
      rw [List.forall_mem_append, List.forall_mem_append]
      exact ⟨⟨wire_tiles i 0, wire_tiles i 1⟩, wire_tiles i 2⟩
    exact hh d h
  · intro d ej _ h
    have hh : ∀ e ∈ checks ej, ∃ x y, e = tile x y := by
      simp [checks, test, tap, fixed]
    exact hh d h

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
