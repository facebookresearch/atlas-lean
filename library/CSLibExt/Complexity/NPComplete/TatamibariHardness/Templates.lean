/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Wire

/-!
# Tatamibari tiles

Each tile occupies 18 rows and 26 slots, sharing its last clue column with the next
tile. Only the shape determines the clue positions. An annotated tile also specifies
a witness for the cuts, with a prescribed interface on each side.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open Slots

/-- Tile shapes. The four flags of a bar specify west, east, north and south ports.
The flags of a literal specify polarity and whether its input is above it. -/
inductive Shape
  | blank
  | bar (west east north south : Bool)
  | literal (positive north : Bool)
  | start
  | through
  | finish
  | margin
  deriving DecidableEq

namespace Shape

/-- The horizontal distances between successive clues in local row `y` of the shape.
Rows of a tile are numbered from 0 through 17. -/
def gaps (t : Shape) (y : ℕ) : List ℕ :=
  let filler (k : ℕ) := List.replicate k 3 ++ [2] ++ List.replicate (8 - k) 3
  let background := filler ([2, 3, 5, 2, 6, 2, 6, 2].getD (min (min y (17 - y)) 7) 2)
  match t with
  | .blank => background
  | .margin => filler 2
  | .bar w e n s =>
    if y = 8 ∨ y = 9 then barGaps w e
    else if (y < 8 ∧ n) ∨ (9 < y ∧ s) then legGaps else background
  | .literal p n =>
    if y = 8 then literalGaps p
    else if (y < 8 ∧ n) ∨ (8 < y ∧ !n) then legGaps
    else if y = 7 ∨ y = 9 then auxiliaryGaps p else background
  | .start => if y = 8 then startGaps else background
  | .through => if y = 8 then List.replicate 13 2 else background
  | .finish => if y = 8 then endGaps else background

private def good (t : Shape) : Bool :=
  (List.range 18).all fun y =>
    (t.gaps y).sum == 26 && (t.gaps y).all fun d => decide (0 < d ∧ d ≤ 3)

private theorem checked (t : Shape) : good t = true := by
  cases t with
  | bar w e n s => revert w e n s; decide +kernel
  | literal p n => revert p n; decide +kernel
  | _ => decide +kernel

/-- Each local row below 18 has total gap length 26 with all gaps between 1 and 3. -/
theorem gaps_spec (t : Shape) {y : ℕ} (hy : y < 18) :
    (t.gaps y).sum = 26 ∧ ∀ d ∈ t.gaps y, 0 < d ∧ d ≤ 3 := by
  have h := List.all_eq_true.mp (checked t) y (List.mem_range.mpr hy)
  simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using h

end Shape

/-- Labels at the vertical sides of tiles. A bar transmits a bit on two rows and a
clause transmits a phase on its middle row. -/
inductive Side
  | closed
  | bar (bit : Bool)
  | clause (phase : Bool)
  deriving DecidableEq

/-- An annotated tile for constructing a solution. A literal either preserves a
given phase or drops it from true to false when its bit matches its polarity. -/
inductive Stamp
  | blank
  | bar (west east north south bit : Bool)
  | literal (positive north bit phase : Bool)
  | drop (positive north : Bool)
  | start
  | through (phase : Bool)
  | finish
  | margin

namespace Stamp

/-- Forget a witness's bit and phase choices. A bar without any ports is blank. -/
def shape : Stamp → Shape
  | .blank => .blank
  | .bar w e n s _ => if w || e || n || s then .bar w e n s else .blank
  | .literal p n .. | .drop p n => .literal p n
  | .start => .start
  | .through _ => .through
  | .finish => .finish
  | .margin => .margin

/-- The optional bit at the tile's upper edge. -/
def top : Stamp → Option Bool
  | .bar _ _ true _ b | .literal _ true b _ | .drop b true => some b
  | _ => none

/-- The optional bit at the tile's lower edge, before the odd-row inversion. -/
def bottom : Stamp → Option Bool
  | .bar _ _ _ true b | .literal _ false b _ | .drop b false => some b
  | _ => none

/-- The incoming side label on the left edge. -/
def left : Stamp → Side
  | .bar true _ _ _ b => .bar b
  | .literal _ _ _ p | .through p => .clause p
  | .drop .. => .clause true
  | .finish => .clause false
  | _ => .closed

/-- The outgoing side label on the right edge. -/
def right : Stamp → Side
  | .bar _ true _ _ b => .bar b
  | .literal _ _ _ p | .through p => .clause p
  | .drop .. => .clause false
  | .start => .clause true
  | _ => .closed

/-- Witness masks in row order, with bit zero at the left. These choices are used
only to realize an annotated tile. The checks below cover every row and interface. -/
def masks : Stamp → List ℕ
  | .blank | .bar false false false false _ =>
      [9587018, 21570193, 35951690, 9587345, 19174474, 9587345,
       38347850, 19174033, 9587018, 19174036, 9587018, 19174033,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar false false false true false =>
      [9587018, 19473041, 9737290, 19024529, 9737290, 19024529,
       9770058, 19040913, 9786698, 19573396, 9720906, 19441809,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar false false false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 11184778, 21321044, 9609866, 19158289,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar false false true false false =>
      [9589322, 19441809, 9720906, 19047057, 9720906, 19047057,
       9720906, 19047057, 9786698, 19573396, 9720138, 19440273,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar false false true false true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 11184778, 21321044, 9609866, 19220753,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar false false true true false =>
      [9589322, 19441809, 9720906, 19047057, 9720906, 19047057,
       9720906, 19047057, 9786698, 19573396, 9720906, 19441809,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar false false true true true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 11184778, 21321044, 9609866, 19158289,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar false true false false false =>
      [9587018, 19473041, 34903114, 10635921, 18125898, 10635921,
       18158666, 10652305, 22369610, 44739220, 18108746, 11051665,
       34752842, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar false true false false true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 44739210, 22369620, 10658442, 21317905,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar false true false true false =>
      [9587018, 19473041, 34903114, 10635921, 18125898, 10635921,
       18158666, 10652305, 22369610, 44739220, 18109514, 11053201,
       34755146, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar false true false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 44739210, 22369620, 10658442, 21255441,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar false true true false false =>
      [9589322, 19441809, 34886730, 10658449, 18109514, 10658449,
       18109514, 10658449, 22369610, 44739220, 18108746, 11051665,
       34752842, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar false true true false true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 44739210, 22369620, 10658442, 21317905,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar false true true true false =>
      [9589322, 19441809, 34886730, 10658449, 18109514, 10658449,
       18109514, 10658449, 22369610, 44739220, 18109514, 11053201,
       34755146, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar false true true true true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 44739210, 22369620, 10658442, 21255441,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar true false false false false =>
      [9587018, 19473057, 9737298, 19024521, 9737298, 19024521,
       9770068, 19040906, 9786709, 19573418, 9720148, 19440289,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar true false false false true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 11184810, 21321045, 9609866, 19220753,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar true false false true false =>
      [9587018, 19473057, 9737298, 19024521, 9737298, 19024521,
       9770068, 19040906, 9786709, 19573418, 9720916, 19441825,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar true false false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 11184810, 21321045, 9609866, 19158289,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar true false true false false =>
      [9589322, 19441825, 9720914, 19047049, 9720914, 19047049,
       9720916, 19047050, 9786709, 19573418, 9720148, 19440289,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar true false true false true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 11184810, 21321045, 9609866, 19220753,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar true false true true false =>
      [9589322, 19441825, 9720914, 19047049, 9720914, 19047049,
       9720916, 19047050, 9786709, 19573418, 9720916, 19441825,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar true false true true true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 11184810, 21321045, 9609866, 19158289,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar true true false false false =>
      [9587018, 19473057, 34903122, 10635913, 18125906, 10635913,
       18158676, 10652298, 22369621, 44739242, 18108756, 11051681,
       34752842, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar true true false false true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 44739242, 22369621, 10658442, 21317905,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar true true false true false =>
      [9587018, 19473057, 34903122, 10635913, 18125906, 10635913,
       18158676, 10652298, 22369621, 44739242, 18109524, 11053217,
       34755146, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar true true false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 44739242, 22369621, 10658442, 21255441,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .bar true true true false false =>
      [9589322, 19441825, 34886738, 10658441, 18109522, 10658441,
       18109524, 10658442, 22369621, 44739242, 18108756, 11051681,
       34752842, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .bar true true true false true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 44739242, 22369621, 10658442, 21317905,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .bar true true true true false =>
      [9589322, 19441825, 34886738, 10658441, 18109522, 10658441,
       18109524, 10658442, 22369621, 44739242, 18109524, 11053217,
       34755146, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .bar true true true true true =>
      [9609802, 21255441, 10658442, 18109521, 10658442, 18109521,
       10658442, 18109521, 44739242, 22369621, 10658442, 21255441,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .literal false false false false =>
      [9587018, 19436193, 34949394, 10658889, 18158226, 10635593,
       18125988, 11151954, 22369449, 11053332, 34755146, 19178641,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .drop false false =>
      [9587018, 19436177, 34949386, 10658897, 18158218, 10635601,
       18125962, 11151953, 22369450, 11053332, 34755146, 19178641,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .literal false false false true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       10785930, 22162001, 44651690, 21276948, 9589322, 19178641,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .literal false false true false =>
      [9587018, 19473057, 34903122, 10635913, 18125906, 10635913,
       18162772, 11178634, 22366549, 10654346, 38349092, 19158161,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .literal false false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       10785930, 22104657, 44737706, 21254740, 9611530, 19158161,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .literal false true false false =>
      [9589322, 19441825, 34886738, 10658441, 18109522, 10658441,
       18109524, 10658442, 22366549, 11178634, 34883924, 19436193,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .drop false true =>
      [9589322, 19441937, 34886794, 10658385, 18109578, 10658385,
       18109578, 10658385, 22369450, 11151956, 34903178, 19548433,
       9774154, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal false true false true =>
      [9589322, 19441937, 34886794, 10658385, 18109578, 10658385,
       18109578, 10658385, 39146666, 19540564, 9737354, 19548433,
       9774154, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal false true true false =>
      [9609802, 19420321, 34908242, 10637961, 18130002, 10637961,
       18162772, 10654346, 22366549, 11178634, 34883924, 19436193,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal false true true true =>
      [9609802, 21255441, 10659978, 18109009, 10658954, 18109009,
       10658954, 18109009, 44737706, 22104660, 10785930, 21645585,
       9774154, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal true false false false =>
      [9587018, 19211425, 34771538, 11084937, 18125394, 11084937,
       18125396, 11085994, 22320469, 11084426, 34755876, 19179665,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .literal true false false true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11047562, 18163025, 44714666, 21275924, 9589322, 19178641,
       9589322, 19178641, 9589322, 19178641, 9589322, 19178644]
  | .literal true false true false =>
      [9587018, 19436193, 34949394, 10658889, 18158226, 10635593,
       18125476, 11093330, 22325929, 11031828, 34775626, 19158161,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .drop true false =>
      [9587018, 19436177, 34949386, 10658897, 18158218, 10635601,
       18125450, 11093329, 22325930, 11031828, 34775626, 19158161,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .literal true false true true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11047562, 18171217, 44608170, 21255444, 9609802, 19158161,
       9609802, 19158161, 9609802, 19158161, 9609802, 19158164]
  | .literal true true false false =>
      [9589322, 19179681, 34755666, 10789513, 17978450, 10789513,
       17978452, 11084426, 22320469, 11094186, 34775380, 19206817,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal true true false true =>
      [9589322, 21275921, 10637962, 18130001, 10637962, 18130001,
       10637962, 18130001, 44714666, 21308756, 9605770, 19220753,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .literal true true true false =>
      [9609802, 19420321, 34908242, 10637961, 18130002, 10637961,
       18130004, 10637962, 22325589, 11093162, 34769236, 19206817,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .drop true true =>
      [9609802, 19420433, 34906762, 10638417, 18129546, 10638417,
       18129546, 10638417, 22325930, 11093332, 34902666, 19548433,
       9774154, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .literal true true true true =>
      [9609802, 19420433, 34906762, 10638417, 18129546, 10638417,
       18129546, 10638417, 39103146, 19481940, 9736842, 19548433,
       9774154, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .start =>
      [9587018, 21566609, 10789450, 17978513, 10789450, 17978513,
       11051594, 18109585, 44739146, 21304468, 9587018, 19174033,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .finish =>
      [9587018, 21570209, 10785874, 17975945, 10785874, 17975945,
       10818644, 17992330, 11097429, 21275274, 9587028, 19174049,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .through false =>
      [9587018, 19473057, 34903122, 10635913, 18125906, 10635913,
       18158676, 10652298, 22369621, 11051658, 34752852, 19174049,
       9587018, 21533329, 35932490, 9605777, 38347850, 19174036]
  | .through true =>
      [9587018, 21533329, 10832138, 17998929, 10818186, 17975633,
       11051658, 18108753, 44739242, 21254484, 9609866, 19220753,
       9610314, 21566097, 35932490, 9605777, 38347850, 19174036]
  | .margin => List.flatten (List.replicate 9 [9587018, 19174036])

/-- Bit mask of occupied slots in local row `y`, zero outside the tile. -/
def mask (t : Stamp) (y : ℕ) := t.masks.getD y 0

private def picks (m : ℕ) (x : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    let z := if m.testBit x then 0 else if m.testBit (x + 1) then 1 else 2
    decide (z < d) && ((List.range d).all fun j => m.testBit (x + j) == (j == z)) &&
      picks m (x + d) ds

private theorem picks_spec {m x d : ℕ} {ds as bs : List ℕ} (h : picks m x ds)
    (e : ds = as ++ d :: bs) : ∃! j, j < d ∧ m.testBit (x + as.sum + j) := by
  subst ds
  induction as generalizing x with
  | nil =>
    rw [List.nil_append, picks] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at h
    obtain ⟨⟨hz, hit⟩, _⟩ := h
    refine ⟨_, ⟨hz, ?_⟩, ?_⟩
    · simpa using hit _ hz
    · rintro j ⟨hj, hj'⟩
      simpa [hit j hj] using hj'
  | cons a as ih =>
    rw [List.cons_append, picks, Bool.and_eq_true] at h
    simpa only [List.sum_cons, Nat.add_assoc] using ih h.2

private def upper : Option Bool → ℕ
  | none => 9587018
  | some false => 9589322
  | some true => 9609802

private def lower : Option Bool → ℕ
  | none => 19174036
  | some false => 19178644
  | some true => 19158164

-- The two sides of a seam cannot both use the slot on their side of it.
private def orientation (side : Side) (y : ℕ) : Bool :=
  if y = 8 ∨ y = 9 then
    match side with
    | .closed => false
    | .bar b => if y = 8 then b else !b
    | .clause p => p
  else y % 2 == 0

private def rowCheck (t : Stamp) (y : ℕ) : Bool :=
  let m := t.mask y
  picks m 0 (t.shape.gaps y) && (m &&& (m >>> 1) == 0) &&
    (y == 17 || (m &&& t.mask (y + 1) == 0)) &&
    (!m.testBit 0 || !orientation t.left y) && (!m.testBit 25 || orientation t.right y)

private def check (t : Stamp) : Bool :=
  t.mask 0 == upper t.top && t.mask 17 == lower t.bottom &&
    (List.range 18).all (rowCheck t)

private theorem checked (t : Stamp) : check t = true := by
  cases t with
  | bar w e n s b => revert w e n s b; decide +kernel
  | literal p n b v => revert p n b v; decide +kernel
  | drop p n => revert p n; decide +kernel
  | through p => revert p; decide +kernel
  | _ => decide +kernel

private theorem row_spec (t : Stamp) {y : ℕ} (hy : y < 18) :
    picks (t.mask y) 0 (t.shape.gaps y) ∧ t.mask y &&& (t.mask y >>> 1) = 0 ∧
      (y = 17 ∨ t.mask y &&& t.mask (y + 1) = 0) ∧
      ((t.mask y).testBit 0 = false ∨ orientation t.left y = false) ∧
      ((t.mask y).testBit 25 = false ∨ orientation t.right y = true) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (checked t)).2 y
    (List.mem_range.mpr hy)
  simpa only [rowCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    and_assoc] using h

/-- The mask of each row below 18 selects exactly one slot in each gap of the shape.
The gap starts at the sum of all earlier gaps. -/
theorem one_per_gap (t : Stamp) {y d : ℕ} {as bs : List ℕ} (hy : y < 18)
    (e : t.shape.gaps y = as ++ d :: bs) :
    ∃! j, j < d ∧ (t.mask y).testBit (as.sum + j) := by
  simpa using picks_spec (t.row_spec hy).1 e

/-- By `Nat.testBit_and`, masks with zero bitwise intersection cannot both use slot `j`. -/
private theorem disjoint {m n j : ℕ} (h : m &&& n = 0)
    (hm : m.testBit j) (hn : n.testBit j) : False := by
  have eq := Nat.testBit_and m n j
  simp [h, hm, hn] at eq

/-- Within a row below 18 the mask never selects two consecutive slots. -/
theorem separated (t : Stamp) {y j : ℕ} (hy : y < 18) (h : (t.mask y).testBit j) :
    ¬(t.mask y).testBit (j + 1) := by
  intro g
  apply disjoint (t.row_spec hy).2.1 h
  rwa [Nat.testBit_shiftRight, Nat.add_comm]

/-- The masks of successive rows within a tile have no occupied slot in common. -/
theorem adjacent (t : Stamp) {y j : ℕ} (hy : y < 17) (h : (t.mask y).testBit j) :
    ¬(t.mask (y + 1)).testBit j :=
  disjoint ((t.row_spec (by omega : y < 18)).2.2.1.resolve_left (by omega)) h

/-- Matching left and right labels exclude consecutive slots across a horizontal
join in every row of the two tiles. -/
theorem horizontal {t u : Stamp} (h : t.right = u.left) {y : ℕ} (hy : y < 18)
    (ht : (t.mask y).testBit 25) : ¬(u.mask y).testBit 0 := by
  intro hu
  have a := (t.row_spec hy).2.2.2.2.resolve_left (by simp [ht])
  have b := (u.row_spec hy).2.2.2.1.resolve_left (by simp [hu])
  simp [h, b] at a

/-- Matching upper and lower contacts give disjoint masks at a vertical join,
also when both contacts are absent. -/
theorem vertical {t u : Stamp} (h : t.bottom = u.top) {j : ℕ} (ht : (t.mask 17).testBit j) :
    ¬(u.mask 0).testBit j := by
  have bot (v : Stamp) : v.mask 17 = lower v.bottom :=
    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (checked v)).1).2
  have top' (v : Stamp) : v.mask 0 = upper v.top :=
    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (checked v)).1).1
  apply disjoint (m := t.mask 17) (n := u.mask 0) _ ht
  rw [bot, top', h]
  cases u.top with
  | none => decide
  | some b => cases b <;> decide

/-- In each margin row below 18, slots 0 and 25 are unoccupied. -/
theorem margin_clear {y : ℕ} (hy : y < 18) :
    (margin.mask y).testBit 0 = false ∧ (margin.mask y).testBit 25 = false := by
  have h : (List.range 18).all (fun j =>
      !(margin.mask j).testBit 0 && !(margin.mask j).testBit 25) = true := by decide +kernel
  simpa using List.all_eq_true.mp h y (List.mem_range.mpr hy)

end Stamp

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
