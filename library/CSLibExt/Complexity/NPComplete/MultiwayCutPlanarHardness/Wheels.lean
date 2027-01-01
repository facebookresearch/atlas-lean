/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Energy
public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Segments

/-! # Terminal wheels and signed links

Rows have a spare tile below them, and columns have a spare tile on either side. Thus even a
free port can pin its label to the satellite on a continuation into the margin. The first 46
layers of the array are terminals: eight hubs and two satellite slots per potential link.
Weights here are repetitions. The final graph gives each occurrence a private subdivision.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

/-- Size of a layer including the margin. -/
def Board.area (b : Board) : ℕ := (b.m + 1) * (2 * b.n + 2)

/-- Vertex address with the column as the fastest varying index. -/
def Board.atPos (b : Board) (s r c : ℕ) : ℕ := b.area * s + (r * (2 * b.n + 2) + c)

/-- Decode an address into its layer, row, and column, in that order. -/
def Board.coords (b : Board) (u : ℕ) : ℕ × ℕ × ℕ :=
  (u / b.area, u % b.area / (2 * b.n + 2), u % b.area % (2 * b.n + 2))

/-- Two vertex addresses on a board are equal if they decode to the same layer, row and column. -/
theorem Board.coords_injective (b : Board) : Function.Injective b.coords := by
  intro u v huv
  obtain ⟨h₁, h₂, h₃⟩ := (show u / b.area = v / b.area ∧
      u % b.area / (2 * b.n + 2) = v % b.area / (2 * b.n + 2) ∧
      u % b.area % (2 * b.n + 2) = v % b.area % (2 * b.n + 2) by
    simpa only [coords, Prod.mk.injEq] using huv)
  have he : u % b.area = v % b.area := by
    calc
      _ = _ := (Nat.div_add_mod (u % b.area) (2 * b.n + 2)).symm
      _ = _ := by rw [h₂, h₃, Nat.div_add_mod]
  calc
    _ = _ := (Nat.div_add_mod u b.area).symm
    _ = _ := by rw [h₁, he, Nat.div_add_mod]

private theorem Board.cell_lt (b : Board) {r c : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1) :
    r * (2 * b.n + 2) + c < b.area := by
  unfold area
  rw [Nat.succ_mul b.m]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 * b.n + 2) hr) (by omega)

/-- For `r ≤ b.m` and `c ≤ 2 * b.n + 1`, decoding the address at layer `s`, row `r` and column
`c` recovers `(s, r, c)` for any layer. -/
theorem Board.coords_atPos (b : Board) {r c : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1)
    (s : ℕ) : b.coords (b.atPos s r c) = (s, r, c) := by
  have ht := b.cell_lt hr hc
  have ha : 0 < b.area := Nat.zero_lt_of_lt ht
  have hc' : c < 2 * b.n + 2 := by omega
  simp only [coords, atPos, Nat.mul_add_div ha, Nat.div_eq_of_lt ht, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_mod_of_lt hc']
  rw [Nat.mul_comm r, Nat.mul_add_div (by omega : 2 * b.n + 2 > 0),
    Nat.div_eq_of_lt hc', Nat.add_zero]

/-- If `r ≤ b.m`, `c ≤ 2 * b.n + 1` and `s < k`, the address at layer `s`, row `r` and column
`c` is below `b.area * k`. -/
theorem Board.atPos_lt (b : Board) {r c s k : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1)
    (hs : s < k) : b.atPos s r c < b.area * k := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left b.area (show s + 1 ≤ k from hs))
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left (b.cell_lt hr hc) _

/-- Positions `0` through `7` are hubs and `8` through `43` are rim vertices. -/
def Board.point (b : Board) (r c p : ℕ) : ℕ :=
  b.atPos (if p < 8 then p else 38 + p) r c

/-- The framework link in a tile. The last three link positions go down, right and right
along the top, respectively. Columns here include the left margin. -/
def Board.link (b : Board) (r c k : ℕ) : Edge :=
  let p := b.point r c
  if k = 16 then (p 20, b.point (r + 1) c 13)
  else if k = 17 then (p 24, b.point r (c + 1) 14)
  else if k = 18 then (p 13, b.point r (c + 1) 13)
  else (p (ports k).1, p (ports k).2)

/-- The satellite of a rim position. Nonnegative links share the first satellite. Here `i,j`
index actual tests starting at zero, so tile column `j+1` accounts for the left margin. -/
def Board.sat (b : Board) (i j p : ℕ) : ℕ :=
  if p = 13 then
    if i = 0 then
      if j % 2 = 0 then b.atPos 26 i (j + 1) else b.atPos 45 i j
    else b.atPos 24 (i - 1) (j + 1)
  else if p = 14 then b.atPos 25 i j
  else if p = 20 then b.atPos 24 i (j + 1)
  else if p = 24 then b.atPos 25 i (j + 1)
  else
    let k := (List.range 16).findIdx fun l => (ports l).1 == p || (ports l).2 == p
    let second := decide (coeff (b.flag i j) k < 0) && (ports k).2 == p
    b.atPos ((if second then 27 else 8) + k) i (j + 1)

/-- Cyclic neighbors, in order. -/
def cyclePairs (v : ℕ) : List Edge := (rim v).zip ((rim v).rotate 1)

/-- Spokes, satellite pins and the rim cycle of hub `v`. -/
def Board.wheel (b : Board) (i j v : ℕ) : List Edge :=
  let p := b.point i (j + 1)
  (cyclePairs v).flatMap fun (s, t) =>
    let d := if s = (rim v).headD 0 then bonus (b.flag i j) v else 0
    List.replicate (512 + d) (p s, p v) ++ List.replicate 640 (p s, b.sat i j s) ++
      List.replicate 128 (p s, p t)

/-- A negative coefficient introduces a vertex pinned equally to two distinct satellites. -/
def Board.connector (b : Board) (r c k : ℕ) (w : ℤ) : List Edge :=
  let e := b.link r c k
  let q := b.atPos (82 + k) r c
  if w < 0 then
    List.replicate 512 (q, b.atPos (8 + k) r c) ++
    List.replicate 512 (q, b.atPos (27 + k) r c) ++
    List.replicate w.natAbs (q, e.1) ++ List.replicate w.natAbs (q, e.2)
  else List.replicate w.toNat e

/-- The part of a tile independent of the boundary tests. -/
def Board.tile (b : Board) (i j : ℕ) : List Edge :=
  (List.range 8).flatMap (b.wheel i j) ++ (List.range 16).flatMap fun k =>
    b.connector i (j + 1) k (coeff (b.flag i j) k)

/-- An equality test (or opposition test for the top links) includes one unary correction at
both endpoint wheels. -/
def Board.test (b : Board) (r c k : ℕ) : List Edge :=
  let e := b.link r c k
  let pins := if k = 16 then [(e.1, b.point r c 2), (e.2, b.point (r + 1) c 0)]
    else if k = 17 then [(e.1, b.point r c 3), (e.2, b.point r (c + 1) 1)]
    else [(e.1, b.point r c 0), (e.2, b.point r (c + 1) 0)]
  pins ++ b.connector r c k (if k = 18 then -2 else 2)

/-- One pin at each end sets the horizontal signal to false on entry and true on exit. -/
def Board.ends (b : Board) (i : ℕ) : List Edge :=
  [(b.point i 1 14, b.atPos 25 i 0), (b.point i (2 * b.n) 24, b.point i (2 * b.n) 3)]

/-- All weighted edges, expanded with multiplicity. -/
def Board.edges (b : Board) : List Edge :=
  ((List.range b.m).flatMap fun i => (List.range (2 * b.n)).flatMap (b.tile i)) ++
  ((List.range b.m).flatMap fun i => b.ends i ++
    (List.range (2 * b.n - 1)).flatMap fun j => b.test i (j + 1) 17) ++
  ((List.range (b.m - 1)).flatMap fun i =>
    (List.range (2 * b.n)).flatMap fun j => b.test i (j + 1) 16) ++
  (List.range b.n).flatMap fun k => b.test 0 (2 * k + 1) 18

/-- Sum of the internal tile minima, two per equality test, and 515 per opposition test.
These test costs are lower bounds when the rims are uniform and terminals have their own labels. -/
def Board.budget (b : Board) : ℕ :=
  ((List.range b.m).map fun i =>
    ((List.range (2 * b.n)).map fun j => fee (b.flag i j)).sum).sum +
  b.m * ((2 * b.n - 1) * 2) + (b.m - 1) * (2 * b.n * 2) + b.n * 515

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
