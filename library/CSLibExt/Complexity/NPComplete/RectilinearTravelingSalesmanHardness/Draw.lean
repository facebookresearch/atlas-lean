/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Circuit

/-!
# Emitting translated copies of a fixed patch

Emit the gate tiles and the signal tiles in two separate passes. This
preserves the exact list order of the closed circuit. Within a pass each
horizontal join concatenates two point lists and increments the column
offset, and each vertical join does the same for the row offset.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit

open Lanes Patch

@[expose] public section

/-- Emit one pass of the patch with top left cell at `(x, y)`. -/
def draw (b : Bool) (x y : ℕ) (p : Patch) : List Diamond :=
  (if b then p.signals else p.gates).flatMap fun t => (shift (x, y) t).points b

/-- Emit a horizontal bank of copies of a one-lane patch. -/
def repeatLane (b : Bool) (x y n : ℕ) (p : Patch) : List Diamond :=
  (List.range n).flatMap fun i => draw b (x + 36 * i) y p

/-- Emit one active pair with its straight wires at height offset `y`. -/
def active (b : Bool) (y j k : ℕ) (s : Option Bool) : List Diamond :=
  repeatLane b 0 y j straight ++ (draw b (36 * j) y (pair s) ++
    repeatLane b (36 * j + 72) y k straight)

/-- Emit the accumulator endpoint followed by the variable endpoints. -/
def boundary (b : Bool) (y n : ℕ) (a d : Chip) : List Diamond :=
  draw b 0 y (stub a) ++ repeatLane b 36 y n (stub d)

end

variable {p q : Patch} {w h : ℕ}

/-- Drawing both passes at the origin is the original field enumeration. -/
public theorem origin (p : Patch) :
    draw false 0 0 p ++ draw true 0 0 p = field p.gates p.signals := by
  have he (t : Tile) : shift (0, 0) t = t := by
    change shift 0 t = t
    simp [shift]
  simp [draw, field, he]

private theorem distribute (b : Bool) (a r : Cell) (l s : List Tile) :
    (l ++ s.map (shift r)).flatMap (fun t => (shift a t).points b) =
      l.flatMap (fun t => (shift a t).points b) ++
        s.flatMap (fun t => (shift (a + r) t).points b) := by
  rw [List.flatMap_append, List.flatMap_map]
  simp only [shift, add_assoc]

/-- If the left width is a natural number `w`, horizontal composition advances
the cell offset by `w`. -/
public theorem horizontal (hw : p.w = ↑w) (b : Bool) (x y : ℕ) (q : Patch) :
    draw b x y (p.beside q) = draw b x y p ++ draw b (x + w) y q := by
  have he : ((x, y) : Cell) + ((p.w, 0) : Cell) = ((↑(x + w), ↑y) : Cell) := by
    simp [hw]
  cases b <;> simp only [draw, beside, Bool.false_eq_true, ↓reduceIte, distribute, he]

/-- If the upper height is a natural number `h`, vertical composition advances
the cell offset by `h`. -/
public theorem vertical (hh : p.h = ↑h) (b : Bool) (x y : ℕ) (q : Patch) :
    draw b x y (p.stack q) = draw b x y p ++ draw b x (y + h) q := by
  have he : ((x, y) : Cell) + ((0, p.h) : Cell) = ((↑x, ↑(y + h)) : Cell) := by
    simp [hh]
  cases b <;> simp only [draw, stack, Bool.false_eq_true, ↓reduceIte, distribute, he]

/-- The range loop agrees with the lane bank when a lane has width 36. -/
public theorem repeated (hw : p.w = width) (b : Bool) (x y n : ℕ) :
    draw b x y (copies p n) = repeatLane b x y n p := by
  induction n generalizing x with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [copies, horizontal (w := 36) hw, ih]
    unfold repeatLane
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [show x + 36 + 36 * i = x + 36 * (i + 1) by omega]

/-- Emit a pair layer with `j` preceding and `k` following wires. -/
public theorem draw_layer (b : Bool) (y j k : ℕ) (s : Option Bool) :
    draw b 0 y (layer j k s) = active b y j k s := by
  have hw : (copies straight j).w = ↑(36 * j) := by
    rw [(bank j).wide]
    simp [span, width]
  rw [layer, horizontal hw, horizontal (w := 72) (pair_size s).1,
    repeated straight_size.1, repeated straight_size.1, Nat.zero_add]
  rfl

/-- Emit an endpoint row of one distinguished chip and `n` variable chips.
Both chips must occupy a single slot. -/
public theorem draw_ends (b : Bool) (y n : ℕ) (a d : Chip)
    (ha : (stub a).w = width) (hd : (stub d).w = width) :
    draw b 0 y (ends n a d) = boundary b y n a d := by
  rw [ends, horizontal (w := 36) ha, repeated hd]
  rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
