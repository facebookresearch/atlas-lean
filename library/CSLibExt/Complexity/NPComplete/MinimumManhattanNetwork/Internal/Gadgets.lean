/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Routes
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityB0CPGSatDecPolyManyOneRedThreeColorabilityB0CPG
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GridNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The gadgets of the reduction to MINIMUM MANHATTAN NETWORK

The eight gadget shapes of the reduction of Chin, Guo and Sun (NEGATOR, SPLITTER, the two TURN
gadgets, CLAUSE, the two ADAPTOR gadgets and DUMMY), in units of the source. A gadget is an
axis-parallel box `[0, W] × [0, H]` with black points at its lower left corner `b₁ = (0, 0)` and at
its upper right corner `b₂ = (W, H)`, one or two grey points inside, and strips along some of its
sides, each of its own width. A white point sits next to each grey point, up and to the left of the
first one and down and to the right of the second one.

A path in a strip runs along one border of the strip. The value of the strip is `true` for its left
border (vertical strip) or its upper border (horizontal strip), and `false` for the other one. The
table `localLength` has an entry for every gadget and all values of its strips. In the source this
is the least total length of segments inside the gadget that, together with the forced segments and
the strip paths, give shortest rectilinear paths between all pairs of points of the gadget other
than a white point and its grey neighbour, where the distance of such neighbours counts as zero. The
cost of an assignment is this length plus `10` for every strip path that leaves the border of the
box (`potential`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722, §3.2–3.4, Figs. 8–19 and Tables 1–6, formalized here. Two
labels are read differently, so that the tables hold: the strip on the right of SPLITTER (Fig. 13)
has width 20, as drawn, and the strip on the right of CLAUSE (Fig. 16) has the value `true` on its
left border, as in every other gadget. The source has no table for the second forms of TURN and
ADAPTOR. The second TURN is the first one after a half turn, and the second ADAPTOR is the first one
reflected in the line `x = y`. Both maps exchange the two values of a strip, so their entries are
those of the first form for the opposite values.

Two facts about the table are proved. For a gadget placed with a scale `σ ≥ 4`, the segments needed
inside it have length at least `σ * localLength s v - 4` (`localLength_le_netLength` in
`GadgetBounds`). For an assignment of least cost, there is a list of segments of length
`localLength s v`, in units of the source, that together with the sides without a strip and the
strip paths contains shortest routes between five pairs of points (`localCheck_of_cost` in
`Forward`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

/-- A side of the box of a gadget. -/
inductive Side
  | left
  | right
  | top
  | bottom
  deriving DecidableEq

/-- The shape of a gadget: the width `W` and the height `H` of its box `[0, W] × [0, H]`, its two
grey points `g₁` and `g₂` (which may coincide), and its strips, each given by a side of the box and
a width. -/
structure Shape where
  /-- The width of the box. -/
  W : ℕ
  /-- The height of the box. -/
  H : ℕ
  /-- The first grey point. -/
  g₁ : ℕ × ℕ
  /-- The second grey point. -/
  g₂ : ℕ × ℕ
  /-- The strips: the side of the box along which each one runs, and its width. -/
  strips : List (Side × ℕ)
  deriving DecidableEq

/-- The gadget NEGATOR, with a strip on the top (value `v₁`) and one on the left (value `v₂`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 8). -/
def negator : Shape := ⟨80, 80, (40, 40), (60, 20), [(.top, 20), (.left, 20)]⟩

/-- The gadget SPLITTER, with strips of width 20 on the left (value `v₁`), on the right (value `v₂`)
and at the bottom (value `v₃`), where the width of the strip on the right is the one with which the
figure is drawn, not that of its label, 15, which does not fit Table 2.

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 13). -/
def splitter : Shape := ⟨62, 77, (32, 70), (35, 30), [(.left, 20), (.right, 20), (.bottom, 20)]⟩

/-- The first form of the gadget TURN, with a strip on the top (value `v₁`) and one on the right
(value `v₂`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 14). -/
def turnA : Shape := ⟨60, 60, (20, 20), (20, 20), [(.top, 20), (.right, 20)]⟩

/-- The second form of the gadget TURN, with a strip at the bottom (value `v₁`) and one on the left
(value `v₂`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 15). -/
def turnB : Shape := ⟨60, 60, (40, 40), (40, 40), [(.bottom, 20), (.left, 20)]⟩

/-- The gadget CLAUSE, with a strip of width 20 on the left (value `v₁`) and strips of width 10 on
the right (value `v₂`) and on the top (value `v₃`), where `true` stands for the left border of the
strip on the right, as in the other gadgets and as Table 4 needs, although the figure writes the two
values of `v₂` at the opposite borders.

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 16). -/
def clause : Shape := ⟨70, 50, (30, 30), (50, 10), [(.left, 20), (.right, 10), (.top, 10)]⟩

/-- The first form of the gadget ADAPTOR, with a strip of width 20 on the right (value `v₁`) and one
of width 10 on the left (value `v₂`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 17). -/
def adaptorA : Shape := ⟨52, 43, (20, 38), (25, 18), [(.right, 20), (.left, 10)]⟩

/-- The second form of the gadget ADAPTOR, with a strip of width 20 on the top (value `v₁`) and one
of width 10 at the bottom (value `v₂`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 18). -/
def adaptorB : Shape := ⟨43, 52, (18, 25), (38, 20), [(.top, 20), (.bottom, 10)]⟩

/-- The gadget DUMMY, with one strip, on the right (value `v₁`).

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Fig. 19). -/
def dummy : Shape := ⟨50, 40, (20, 20), (20, 20), [(.right, 20)]⟩

/-- The table of the local lengths of the eight gadgets: a number for every list `v` of values of
the strips, in the order of `Shape.strips`, and `0` for a list of the wrong length and for other
shapes. The entries for the second forms of TURN and ADAPTOR are those of the first forms for the
opposite values. The lower bound that these numbers give for a network inside a gadget is
`localLength_le_netLength`.

Source: F. Y. L. Chin, Z. Guo and H. Sun, *Minimum Manhattan network is NP-complete*, Discrete
Comput. Geom. 45(4) (2011), 701–722 (Tables 1–6). -/
def localLength : Shape → List Bool → ℕ
  | s, v =>
    if s = negator then
      match v with
      | [false, false] => 100 | [false, true] => 100 | [true, false] => 100
      | [true, true] => 120 | _ => 0
    else if s = splitter then
      match v with
      | [false, false, false] => 77 | [false, false, true] => 72
      | [false, true, false] => 69 | [false, true, true] => 67
      | [true, false, false] => 107 | [true, false, true] => 87
      | [true, true, false] => 87 | [true, true, true] => 67 | _ => 0
    else if s = turnA then
      match v with
      | [false, false] => 40 | [false, true] => 40 | [true, false] => 60
      | [true, true] => 40 | _ => 0
    else if s = turnB then
      match v with
      | [false, false] => 40 | [false, true] => 60 | [true, false] => 40
      | [true, true] => 40 | _ => 0
    else if s = clause then
      match v with
      | [false, false, false] => 70 | [false, false, true] => 80
      | [false, true, false] => 70 | [false, true, true] => 70
      | [true, false, false] => 80 | [true, false, true] => 90
      | [true, true, false] => 70 | [true, true, true] => 80 | _ => 0
    else if s = adaptorA then
      match v with
      | [false, false] => 55 | [false, true] => 68 | [true, false] => 47
      | [true, true] => 55 | _ => 0
    else if s = adaptorB then
      match v with
      | [false, false] => 55 | [false, true] => 47 | [true, false] => 68
      | [true, true] => 55 | _ => 0
    else if s = dummy then
      match v with
      | [false] => 40 | [true] => 30 | _ => 0
    else 0

/-- Whether the path of a strip, given by its side and its value, leaves the border of the box,
which happens on the left and on the top for the value `false`, and on the right and at the bottom
for the value `true`. -/
def inside : Side → Bool → Bool
  | .left, v => !v
  | .top, v => !v
  | .right, v => v
  | .bottom, v => v

/-- The potential of a list of values of the strips of a gadget: `10` for every strip whose path
leaves the border of the box (`inside`). -/
def potential (s : Shape) (v : List Bool) : ℕ :=
  10 * ((s.strips.zip v).filter fun p => inside p.1.1 p.2).length

/-- The cost of a list of values of the strips of a gadget: its local length plus its potential. -/
def cost (s : Shape) (v : List Bool) : ℕ := localLength s v + potential s v

/-- The cost of NEGATOR is `110` if its two values are different and `120` if they are equal. -/
theorem cost_negator (v₁ v₂ : Bool) : cost negator [v₁, v₂] = if v₁ ≠ v₂ then 110 else 120 := by
  cases v₁ <;> cases v₂ <;> decide

/-- The cost of SPLITTER is at least `87`, with equality exactly when its three values are equal. -/
theorem cost_splitter (v₁ v₂ v₃ : Bool) :
    87 ≤ cost splitter [v₁, v₂, v₃] ∧ (cost splitter [v₁, v₂, v₃] = 87 ↔ v₁ = v₂ ∧ v₂ = v₃) := by
  cases v₁ <;> cases v₂ <;> cases v₃ <;> decide

/-- The cost of the first form of TURN is `50` if its two values are equal and `60` if they are
different. -/
theorem cost_turnA (v₁ v₂ : Bool) : cost turnA [v₁, v₂] = if v₁ = v₂ then 50 else 60 := by
  cases v₁ <;> cases v₂ <;> decide

/-- The cost of the second form of TURN is `50` if its two values are equal and `60` if they are
different. -/
theorem cost_turnB (v₁ v₂ : Bool) : cost turnB [v₁, v₂] = if v₁ = v₂ then 50 else 60 := by
  cases v₁ <;> cases v₂ <;> decide

/-- The cost of CLAUSE is `100` for the values `false`, `true`, `false` of its strips on the left,
on the right and on the top, and `90` for all others. -/
theorem cost_clause (v₁ v₂ v₃ : Bool) :
    cost clause [v₁, v₂, v₃] = if v₁ = false ∧ v₂ = true ∧ v₃ = false then 100 else 90 := by
  cases v₁ <;> cases v₂ <;> cases v₃ <;> decide

/-- The cost of the first form of ADAPTOR is at least `65`, with equality exactly when its two
values are equal. -/
theorem cost_adaptorA (v₁ v₂ : Bool) :
    65 ≤ cost adaptorA [v₁, v₂] ∧ (cost adaptorA [v₁, v₂] = 65 ↔ v₁ = v₂) := by
  cases v₁ <;> cases v₂ <;> decide

/-- The cost of the second form of ADAPTOR is at least `65`, with equality exactly when its two
values are equal. -/
theorem cost_adaptorB (v₁ v₂ : Bool) :
    65 ≤ cost adaptorB [v₁, v₂] ∧ (cost adaptorB [v₁, v₂] = 65 ↔ v₁ = v₂) := by
  cases v₁ <;> cases v₂ <;> decide

/-- The cost of DUMMY is `40` for both values of its strip. -/
theorem cost_dummy (v₁ : Bool) : cost dummy [v₁] = 40 := by
  cases v₁ <;> decide

/-! ### Points of a placed gadget

A gadget placed with scale `σ` and lower left corner `(x, y)` has its black points at `(x, y)` and
`(x + σ W, y + σ H)`, its grey points at `(x, y) + σ g`, and its white points one unit up and to
the left of `g₁` and one unit down and to the right of `g₂`. -/

/-- The first black point of a gadget placed with lower left corner `(x, y)`, which is this corner
for every shape and every scale. -/
def b₁ (_ : Shape) (_ : ℕ) (x y : ℤ) : ℤ × ℤ := (x, y)

/-- The second black point of a gadget placed with scale `σ` and lower left corner `(x, y)`: the
upper right corner `(x + σ W, y + σ H)` of its box. -/
def b₂ (s : Shape) (σ : ℕ) (x y : ℤ) : ℤ × ℤ := (x + σ * s.W, y + σ * s.H)

/-- The first grey point of a gadget placed with scale `σ` and lower left corner `(x, y)`: the point
`(x, y) + σ g₁`. -/
def grey₁ (s : Shape) (σ : ℕ) (x y : ℤ) : ℤ × ℤ := (x + σ * s.g₁.1, y + σ * s.g₁.2)

/-- The second grey point of a gadget placed with scale `σ` and lower left corner `(x, y)`: the
point `(x, y) + σ g₂`. -/
def grey₂ (s : Shape) (σ : ℕ) (x y : ℤ) : ℤ × ℤ := (x + σ * s.g₂.1, y + σ * s.g₂.2)

/-- The first white point of a gadget placed with scale `σ` and lower left corner `(x, y)`: one unit
to the left of and one unit above its first grey point. -/
def white₁ (s : Shape) (σ : ℕ) (x y : ℤ) : ℤ × ℤ :=
  (x + σ * s.g₁.1 - 1, y + σ * s.g₁.2 + 1)

/-- The second white point of a gadget placed with scale `σ` and lower left corner `(x, y)`: one
unit to the right of and one unit below its second grey point. -/
def white₂ (s : Shape) (σ : ℕ) (x y : ℤ) : ℤ × ℤ :=
  (x + σ * s.g₂.1 + 1, y + σ * s.g₂.2 - 1)

/-- The points of a gadget placed with scale `σ` and lower left corner `(x, y)`: its two black
points, its two white points and its grey points, where the second grey point is left out if the
shape has `g₁ = g₂`. -/
def points (s : Shape) (σ : ℕ) (x y : ℤ) : List (ℤ × ℤ) :=
  [b₁ s σ x y, b₂ s σ x y, white₁ s σ x y, white₂ s σ x y, grey₁ s σ x y] ++
    if s.g₁ = s.g₂ then [] else [grey₂ s σ x y]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open ThreeColorabilityB0CPG (gridPoint)

/-! ### The local problem of a placed gadget -/

/-- For one of the eight gadgets, placed with a scale `σ ≥ 1` and lower left corner `(x, y)`, and
one value in `v` for each of its strips, the segments inside its box that do not count for its local
length: the sides of the box without a strip, the segments that join the first white point to the
left and upper side and the second one to the right and lower side, and the parts of the strip paths
in the box, as described at `stripSegs`. For other arguments it is the list with the same
coordinates. -/
noncomputable def freeSegments (s : Shape) (σ : ℕ) (x y : ℤ) (v : List Bool) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let X : ℝ := x
  let Y : ℝ := y
  let X' : ℝ := x + σ * s.W
  let Y' : ℝ := y + σ * s.H
  let w₁ := gridPoint (white₁ s σ x y)
  let w₂ := gridPoint (white₂ s σ x y)
  let has (d : Side) : Bool := s.strips.any fun t => t.1 == d
  let sides :=
    (if has .bottom then [] else [((X, Y), (X', Y))]) ++
    (if has .left then [] else [((X, Y), (X, Y'))]) ++
    (if has .top then [] else [((X, Y'), (X', Y'))]) ++
    (if has .right then [] else [((X', Y), (X', Y'))])
  let whites := [((X, w₁.2), w₁), (w₁, (w₁.1, Y')), (w₂, (X', w₂.2)), ((w₂.1, Y), w₂)]
  let strip (t : Side × ℕ) (b : Bool) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    let a : ℝ := σ * t.2
    match t.1, b with
    | .left, true => [((X, Y), (X, Y'))]
    | .left, false => [((X, Y), (X + a, Y)), ((X + a, Y), (X + a, Y'))]
    | .right, true => [((X' - a, Y), (X' - a, Y')), ((X' - a, Y'), (X', Y'))]
    | .right, false => [((X', Y), (X', Y'))]
    | .top, true => [((X, Y'), (X', Y'))]
    | .top, false => [((X, Y' - a), (X', Y' - a)), ((X', Y' - a), (X', Y'))]
    | .bottom, true => [((X, Y), (X, Y + a)), ((X, Y + a), (X', Y + a))]
    | .bottom, false => [((X, Y), (X', Y))]
  sides ++ whites ++ ((s.strips.zip v).flatMap fun p => strip p.1 p.2)

/-- The pairs of different points of a placed gadget that have to be joined inside it: all pairs
except those of a white point and the grey point next to it. -/
def internalPairs (s : Shape) (σ : ℕ) (x y : ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let P := points s σ x y
  ((P.product P).filter fun pq => decide (pq.1 ≠ pq.2) &&
    !(decide (pq = (white₁ s σ x y, grey₁ s σ x y)) ||
      decide (pq = (grey₁ s σ x y, white₁ s σ x y)) ||
      decide (pq = (white₂ s σ x y, grey₂ s σ x y)) ||
      decide (pq = (grey₂ s σ x y, white₂ s σ x y))))

/-- The eight gadget shapes. -/
def shapes : List Shape := [negator, splitter, turnA, turnB, clause, adaptorA, adaptorB, dummy]

/-- The five gadget shapes with two different grey points. -/
def twoGrey : List Shape := [negator, splitter, clause, adaptorA, adaptorB]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

end

/-!
## The parts of the free segments of a gadget

For one of the eight gadgets, placed with a scale `σ ≥ 1`, and one value for each of its strips, the
free segments are its sides without a strip, the four segments that join its white points to the
sides, and the parts of its strip paths in the box (`freeSegments_eq`). `greyPairs` lists five pairs
of points of a gadget with two grey points: each grey point with each black point, and the two grey
points. For these pairs and a scale `σ ≥ 1`, the segments at the white points can be left out
(`greyRoute_dropWhites`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open Set
open ThreeColorabilityB0CPG (gridPoint)

/-- The sides of the box of a gadget, placed with scale `σ` and lower left corner `(x, y)`, along
which no strip runs. -/
@[expose] public noncomputable def sideSegs (s : Shape) (σ : ℕ) (x y : ℤ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let X : ℝ := x
  let Y : ℝ := y
  let X' : ℝ := x + σ * s.W
  let Y' : ℝ := y + σ * s.H
  let has (d : Side) : Bool := s.strips.any fun t => t.1 == d
  (if has .bottom then [] else [((X, Y), (X', Y))]) ++
    (if has .left then [] else [((X, Y), (X, Y'))]) ++
    (if has .top then [] else [((X, Y'), (X', Y'))]) ++
    (if has .right then [] else [((X', Y), (X', Y'))])

/-- For one of the eight gadgets, placed with a scale `σ ≥ 1` and lower left corner `(x, y)`, the
four segments inside its box that join the first white point to the left and to the upper side and
the second one to the right and to the lower side. For other arguments it is the list with the same
coordinates. -/
@[expose] public noncomputable def whiteSegs (s : Shape) (σ : ℕ) (x y : ℤ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let X : ℝ := x
  let Y : ℝ := y
  let X' : ℝ := x + σ * s.W
  let Y' : ℝ := y + σ * s.H
  let w₁ := gridPoint (white₁ s σ x y)
  let w₂ := gridPoint (white₂ s σ x y)
  [((X, w₁.2), w₁), (w₁, (w₁.1, Y')), (w₂, (X', w₂.2)), ((w₂.1, Y), w₂)]

/-- For one of the eight gadgets, placed with a scale `σ ≥ 1` and lower left corner `(x, y)`, and
one value in `v` for each of its strips, the parts inside its box of the paths of its strips: the
side of the box itself for a strip on the left or on the top with the value `true` and for one on
the right or at the bottom with the value `false`, and otherwise the parallel to this side at
distance `σ a`, where `a` is the width of the strip, with the piece of the neighbouring side from
this parallel to a black point. For other arguments it is the list with the same coordinates, where
`zip` pairs the strips with the values. -/
@[expose] public noncomputable def stripSegs (s : Shape) (σ : ℕ) (x y : ℤ) (v : List Bool) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let X : ℝ := x
  let Y : ℝ := y
  let X' : ℝ := x + σ * s.W
  let Y' : ℝ := y + σ * s.H
  let strip (t : Side × ℕ) (b : Bool) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    let a : ℝ := σ * t.2
    match t.1, b with
    | .left, true => [((X, Y), (X, Y'))]
    | .left, false => [((X, Y), (X + a, Y)), ((X + a, Y), (X + a, Y'))]
    | .right, true => [((X' - a, Y), (X' - a, Y')), ((X' - a, Y'), (X', Y'))]
    | .right, false => [((X', Y), (X', Y'))]
    | .top, true => [((X, Y'), (X', Y'))]
    | .top, false => [((X, Y' - a), (X', Y' - a)), ((X', Y' - a), (X', Y'))]
    | .bottom, true => [((X, Y), (X, Y + a)), ((X, Y + a), (X', Y + a))]
    | .bottom, false => [((X, Y), (X', Y))]
  (s.strips.zip v).flatMap fun p => strip p.1 p.2

private theorem freeSegments_eq (s : Shape) (σ : ℕ) (x y : ℤ) (v : List Bool) :
    freeSegments s σ x y v = sideSegs s σ x y ++ whiteSegs s σ x y ++ stripSegs s σ x y v :=
  rfl

/-- The five grey pairs of a placed gadget: each grey point with each black point, and the two grey
points. -/
@[expose] public def greyPairs (s : Shape) (σ : ℕ) (x y : ℤ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [(gridPoint (grey₁ s σ x y), gridPoint (b₁ s σ x y)),
    (gridPoint (grey₁ s σ x y), gridPoint (b₂ s σ x y)),
    (gridPoint (grey₂ s σ x y), gridPoint (b₁ s σ x y)),
    (gridPoint (grey₂ s σ x y), gridPoint (b₂ s σ x y)),
    (gridPoint (grey₁ s σ x y), gridPoint (grey₂ s σ x y))]

-- The segments of `whiteSegs` for a box of real width `W` and height `H` with lower left corner
-- `(X, Y)` and grey points `(X + a₁, Y + b₁)` and `(X + a₂, Y + b₂)`. The five lemmas after this
-- definition say that they avoid the rectangles of the five grey pairs, if the second grey point is
-- neither to the left of nor above the first one, and the first one is at least `1` away from the
-- left and the upper side and the second one from the right and the lower side.
private def raysAbs (X Y a₁ b₁ a₂ b₂ W H : ℝ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [((X, Y + b₁ + 1), (X + a₁ - 1, Y + b₁ + 1)), ((X + a₁ - 1, Y + b₁ + 1), (X + a₁ - 1, Y + H)),
      ((X + a₂ + 1, Y + b₂ - 1), (X + W, Y + b₂ - 1)), ((X + a₂ + 1, Y), (X + a₂ + 1, Y + b₂ - 1))]

private theorem raysAbs_avoid_g1b1 {X Y a₁ b₁ a₂ b₂ W H : ℝ} (h₁ : a₁ ≤ a₂) (h₂ : b₂ ≤ b₁)
    (h₃ : 1 ≤ a₁) (h₄ : 1 ≤ b₂) (h₅ : b₁ + 1 ≤ H) (h₆ : a₂ + 1 ≤ W)
    {z : ℝ × ℝ}
    (hz : InRect (X + a₁, Y + b₁) z (X, Y)) :
    z ∉ netUnion (raysAbs X Y a₁ b₁ a₂ b₂ W H) := by
  intro hmem
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hmem
  obtain ⟨hz₁, hz₂⟩ := hz
  rw [mem_uIcc] at hz₁ hz₂
  simp only [raysAbs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
  first
  | (rw [mem_segment_of_snd_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])
  | (rw [mem_segment_of_fst_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])

private theorem raysAbs_avoid_g1b2 {X Y a₁ b₁ a₂ b₂ W H : ℝ} (h₁ : a₁ ≤ a₂) (h₂ : b₂ ≤ b₁)
    (h₃ : 1 ≤ a₁) (h₄ : 1 ≤ b₂) (h₅ : b₁ + 1 ≤ H) (h₆ : a₂ + 1 ≤ W)
    {z : ℝ × ℝ}
    (hz : InRect (X + a₁, Y + b₁) z (X + W, Y + H)) :
    z ∉ netUnion (raysAbs X Y a₁ b₁ a₂ b₂ W H) := by
  intro hmem
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hmem
  obtain ⟨hz₁, hz₂⟩ := hz
  rw [mem_uIcc] at hz₁ hz₂
  simp only [raysAbs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
  first
  | (rw [mem_segment_of_snd_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])
  | (rw [mem_segment_of_fst_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])

private theorem raysAbs_avoid_g2b1 {X Y a₁ b₁ a₂ b₂ W H : ℝ} (h₁ : a₁ ≤ a₂) (h₂ : b₂ ≤ b₁)
    (h₃ : 1 ≤ a₁) (h₄ : 1 ≤ b₂) (h₅ : b₁ + 1 ≤ H) (h₆ : a₂ + 1 ≤ W)
    {z : ℝ × ℝ}
    (hz : InRect (X + a₂, Y + b₂) z (X, Y)) :
    z ∉ netUnion (raysAbs X Y a₁ b₁ a₂ b₂ W H) := by
  intro hmem
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hmem
  obtain ⟨hz₁, hz₂⟩ := hz
  rw [mem_uIcc] at hz₁ hz₂
  simp only [raysAbs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
  first
  | (rw [mem_segment_of_snd_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])
  | (rw [mem_segment_of_fst_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])

private theorem raysAbs_avoid_g2b2 {X Y a₁ b₁ a₂ b₂ W H : ℝ} (h₁ : a₁ ≤ a₂) (h₂ : b₂ ≤ b₁)
    (h₃ : 1 ≤ a₁) (h₄ : 1 ≤ b₂) (h₅ : b₁ + 1 ≤ H) (h₆ : a₂ + 1 ≤ W)
    {z : ℝ × ℝ}
    (hz : InRect (X + a₂, Y + b₂) z (X + W, Y + H)) :
    z ∉ netUnion (raysAbs X Y a₁ b₁ a₂ b₂ W H) := by
  intro hmem
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hmem
  obtain ⟨hz₁, hz₂⟩ := hz
  rw [mem_uIcc] at hz₁ hz₂
  simp only [raysAbs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
  first
  | (rw [mem_segment_of_snd_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])
  | (rw [mem_segment_of_fst_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])

private theorem raysAbs_avoid_g1g2 {X Y a₁ b₁ a₂ b₂ W H : ℝ} (h₁ : a₁ ≤ a₂) (h₂ : b₂ ≤ b₁)
    {z : ℝ × ℝ}
    (hz : InRect (X + a₁, Y + b₁) z (X + a₂, Y + b₂)) :
    z ∉ netUnion (raysAbs X Y a₁ b₁ a₂ b₂ W H) := by
  intro hmem
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hmem
  obtain ⟨hz₁, hz₂⟩ := hz
  rw [mem_uIcc] at hz₁ hz₂
  simp only [raysAbs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
  first
  | (rw [mem_segment_of_snd_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])
  | (rw [mem_segment_of_fst_eq] at hzt
     on_goal 2 => rfl
     obtain ⟨e₁, e₂⟩ := hzt
     rw [mem_uIcc] at e₂
     dsimp only at e₁ e₂ hz₁ hz₂
     rcases hz₁ with c₁ | c₁ <;> rcases hz₂ with c₂ | c₂ <;> rcases e₂ with c₃ | c₃ <;>
       linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2])

private theorem whiteSegs_eq (s : Shape) (σ : ℕ) (x y : ℤ) :
    whiteSegs s σ x y = raysAbs x y (σ * s.g₁.1) (σ * s.g₁.2) (σ * s.g₂.1) (σ * s.g₂.2)
      (σ * s.W) (σ * s.H) := by
  simp only [whiteSegs, raysAbs, gridPoint, white₁, white₂]
  push_cast
  ring_nf

-- The facts about the shapes that these lemmas need.
private theorem twoGrey_facts {s : Shape} (hs : s ∈ twoGrey) :
    s.g₁.1 ≤ s.g₂.1 ∧ s.g₂.2 ≤ s.g₁.2 ∧ 1 ≤ s.g₁.1 ∧ 1 ≤ s.g₂.2 ∧ s.g₁.2 + 1 ≤ s.H ∧
      s.g₂.1 + 1 ≤ s.W := by
  simp only [twoGrey, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

-- For a gadget with two grey points placed with scale `σ ≥ 1`, no point of the rectangle of a grey
-- pair lies on one of the segments at the white points.
private theorem whiteSegs_avoid {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 1 ≤ σ) (x y : ℤ)
    {pq : (ℝ × ℝ) × (ℝ × ℝ)} (hpq : pq ∈ greyPairs s σ x y) :
    ∀ z, InRect pq.1 z pq.2 → z ∉ netUnion (whiteSegs s σ x y) := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := twoGrey_facts hs
  have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have c₁ : ((σ : ℝ) * s.g₁.1) ≤ σ * s.g₂.1 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast f₁) (by positivity)
  have c₂ : ((σ : ℝ) * s.g₂.2) ≤ σ * s.g₁.2 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast f₂) (by positivity)
  have c₃ : (1 : ℝ) ≤ σ * s.g₁.1 := by
    have : (1 : ℝ) ≤ s.g₁.1 := by exact_mod_cast f₃
    nlinarith
  have c₄ : (1 : ℝ) ≤ σ * s.g₂.2 := by
    have : (1 : ℝ) ≤ s.g₂.2 := by exact_mod_cast f₄
    nlinarith
  have c₅ : (σ : ℝ) * s.g₁.2 + 1 ≤ σ * s.H := by
    have : (s.g₁.2 : ℝ) + 1 ≤ s.H := by exact_mod_cast f₅
    nlinarith
  have c₆ : (σ : ℝ) * s.g₂.1 + 1 ≤ σ * s.W := by
    have : (s.g₂.1 : ℝ) + 1 ≤ s.W := by exact_mod_cast f₆
    nlinarith
  intro z hz
  rw [whiteSegs_eq]
  simp only [greyPairs, List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with rfl | rfl | rfl | rfl | rfl <;>
  simp only [gridPoint, grey₁, grey₂, b₁, b₂] at hz <;> push_cast at hz
  · exact raysAbs_avoid_g1b1 c₁ c₂ c₃ c₄ c₅ c₆ (by simpa using hz)
  · exact raysAbs_avoid_g1b2 c₁ c₂ c₃ c₄ c₅ c₆ (by simpa using hz)
  · exact raysAbs_avoid_g2b1 c₁ c₂ c₃ c₄ c₅ c₆ (by simpa using hz)
  · exact raysAbs_avoid_g2b2 c₁ c₂ c₃ c₄ c₅ c₆ (by simpa using hz)
  · exact raysAbs_avoid_g1g2 c₁ c₂ (by simpa using hz)

/-- For a gadget with two grey points placed with a scale `σ ≥ 1`, if a network together with the
free segments contains a shortest route between the two points of a grey pair, so does the network
together with only the sides without a strip and the strip paths. -/
public theorem greyRoute_dropWhites {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 1 ≤ σ) (x y : ℤ)
    (v : List Bool) {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {pq : (ℝ × ℝ) × (ℝ × ℝ)}
    (hpq : pq ∈ greyPairs s σ x y)
    (h : ShortestRoute (netUnion (N ++ freeSegments s σ x y v)) pq.1 pq.2) :
    ShortestRoute (netUnion (N ++ (sideSegs s σ x y ++ stripSegs s σ x y v))) pq.1 pq.2 := by
  have e : netUnion (N ++ freeSegments s σ x y v) ⊆
      netUnion (N ++ (sideSegs s σ x y ++ stripSegs s σ x y v)) ∪
        netUnion (whiteSegs s σ x y) := by
    intro z hz
    rw [freeSegments_eq] at hz
    simp only [netUnion_append, Set.mem_union] at hz ⊢
    tauto
  exact (h.mono e).restrict (whiteSegs_avoid hs hσ x y hpq)

/-- The sides of the box `[0, W] × [0, H]` of a gadget shape along which no strip runs. -/
@[expose] public def sideSegs₀ (s : Shape) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let has (d : Side) : Bool := s.strips.any fun t => t.1 == d
  (if has .bottom then [] else [((0, 0), (s.W, 0))]) ++
    (if has .left then [] else [((0, 0), (0, s.H))]) ++
    (if has .top then [] else [((0, s.H), (s.W, s.H))]) ++
    (if has .right then [] else [((s.W, 0), (s.W, s.H))])

/-- For a gadget shape whose strips are no wider than its box `[0, W] × [0, H]`, and one value in
`v` for each of its strips, the parts inside the box of the paths of its strips, as at `stripSegs`.
For other arguments it is the list with the same coordinates, where `zip` pairs the strips with the
values and a difference such as `W - a` of natural numbers is `0` if `a` exceeds `W`. -/
@[expose] public def stripSegs₀ (s : Shape) (v : List Bool) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let strip (t : Side × ℕ) (b : Bool) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    let a := t.2
    match t.1, b with
    | .left, true => [((0, 0), (0, s.H))]
    | .left, false => [((0, 0), (a, 0)), ((a, 0), (a, s.H))]
    | .right, true => [((s.W - a, 0), (s.W - a, s.H)), ((s.W - a, s.H), (s.W, s.H))]
    | .right, false => [((s.W, 0), (s.W, s.H))]
    | .top, true => [((0, s.H), (s.W, s.H))]
    | .top, false => [((0, s.H - a), (s.W, s.H - a)), ((s.W, s.H - a), (s.W, s.H))]
    | .bottom, true => [((0, 0), (0, a)), ((0, a), (s.W, a))]
    | .bottom, false => [((0, 0), (s.W, 0))]
  (s.strips.zip v).flatMap fun p => strip p.1 p.2

/-- The copy of `sideSegs₀ s` with scale `σ` and origin `(x, y)` is `sideSegs s σ x y`. -/
public theorem placeNet_sideSegs₀ (s : Shape) (σ : ℕ) (x y : ℤ) :
    placeNet x y σ (sideSegs₀ s) = sideSegs s σ x y := by
  unfold sideSegs₀ sideSegs
  simp only [placeNet, List.map_append]
  split_ifs <;> simp [place]

/-- If no strip of `s` is wider than the width or the height of the box, the copy of
`stripSegs₀ s v` with scale `σ` and origin `(x, y)` is `stripSegs s σ x y v`. -/
public theorem placeNet_stripSegs₀ (s : Shape) (σ : ℕ) (x y : ℤ) (v : List Bool)
    (hW : ∀ t ∈ s.strips, t.2 ≤ s.W) (hH : ∀ t ∈ s.strips, t.2 ≤ s.H) :
    placeNet x y σ (stripSegs₀ s v) = stripSegs s σ x y v := by
  unfold stripSegs₀ stripSegs placeNet
  rw [List.map_flatMap]
  refine List.flatMap_congr fun p hp => ?_
  have hmem : p.1 ∈ s.strips := (List.of_mem_zip hp).1
  have hw : (p.1.2 : ℝ) ≤ s.W := by exact_mod_cast hW _ hmem
  have hh : (p.1.2 : ℝ) ≤ s.H := by exact_mod_cast hH _ hmem
  obtain ⟨⟨d, a⟩, b⟩ := p
  cases d <;> cases b <;>
    simp [place, Nat.cast_sub (hW _ hmem), Nat.cast_sub (hH _ hmem)] <;> ring_nf

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget
