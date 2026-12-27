/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.CompletePartialOrder

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acute triangulation of the cube

The theorem `MathlibExt.Geometry.AMR37Problem2Wanted.conjecture_holds` gives a triangulation
of the unit cube into tetrahedra with strictly acute dihedral angles.

Integer arithmetic checks the angles and supporting planes for 82 tetrahedra. Cube symmetries
extend the checks to the whole family. Each plane interpolates the squared lengths of the four
vertices in grid coordinates and lies below the other lifted vertices. Its tetrahedron consists
of the cube points where that plane attains the greatest height. Thus the tetrahedra cover the
cube, and ties between distinct planes give common faces with empty interior.

The generating vertices come from E. VanderZee, A. N. Hirani, V. Zharnitsky and D. Guoy,
*A Dihedral Acute Triangulation of the Cube*, arXiv:0905.3715v4, Appendix A, Table 1.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-037-0002`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.AMR37Problem2Wanted

/- Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-037-0002`), CC BY 4.0. -/
/-- Points of `ℝ³`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- The unit cube `[0, 1]³`. -/
def stdCube : Set Point3 :=
  {p | ∀ i : Fin 3, 0 ≤ (WithLp.ofLp p) i ∧ (WithLp.ofLp p) i ≤ 1}

/-- The component of `v` orthogonal to `e`. -/
noncomputable def vecOrth (e v : Point3) : Point3 :=
  v - (inner (𝕜 := ℝ) v e / inner (𝕜 := ℝ) e e) • e

/-- The closed tetrahedron spanned by four points. -/
def tetraHull (v : Fin 4 → Point3) : Set Point3 :=
  (convexHull ℝ) (Set.range v)

/-- A non-degenerate tetrahedron with all dihedral angles acute: for every edge `ab` and the other
two vertices `c`, `d`, the components of `c - b` and `d - b` orthogonal to `a - b` have positive
inner product. -/
def IsAcuteTetrahedron (v : Fin 4 → Point3) : Prop :=
  AffineIndependent ℝ v ∧
  ∀ (a b c d : Fin 4),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      0 < inner (𝕜 := ℝ) (vecOrth (v a - v b) (v c - v b)) (vecOrth (v a - v b) (v d - v b))

/-- A triangulation of the cube by `n` non-degenerate tetrahedra with vertices in the cube: they
cover the cube, have disjoint interiors, and any two meet in a common (possibly empty) face. -/
def IsTriangulation (n : ℕ) (tetras : Fin n → Fin 4 → Point3) : Prop :=
  (∀ i, AffineIndependent ℝ (tetras i)) ∧
  (∀ i, ∀ p ∈ Set.range (tetras i), p ∈ stdCube) ∧
  (Set.iUnion (fun i => tetraHull (tetras i)) = stdCube) ∧
  (∀ i j, i ≠ j → Disjoint (interior (tetraHull (tetras i))) (interior (tetraHull (tetras j)))) ∧
  (∀ i j, i ≠ j → ∃ (s : Set (Fin 4)) (t : Set (Fin 4)),
      tetraHull (tetras i) ∩ tetraHull (tetras j) = (convexHull ℝ) ((tetras i) '' s) ∧
      tetraHull (tetras i) ∩ tetraHull (tetras j) = (convexHull ℝ) ((tetras j) '' t))

/-- The cube has a triangulation into tetrahedra whose dihedral angles are all acute. -/
def conjecture : Prop :=
  ∃ (n : ℕ) (tetras : Fin n → Fin 4 → Point3),
    IsTriangulation n tetras ∧ ∀ i, IsAcuteTetrahedron (tetras i)


private structure Grid where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

private def dot (p q : Grid) := p.x * q.x + p.y * q.y + p.z * q.z

private def diff (p q : Grid) : Grid := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩

private def bound (p : Grid) := 1000 * (|p.x| + |p.y| + |p.z|)

private def inside (p : Grid) : Bool :=
  decide (|p.x| ≤ 1000 ∧ |p.y| ≤ 1000 ∧ |p.z| ≤ 1000)

private inductive Move
  | xy | yz | neg

private def act (m : Move) (p : Grid) : Grid :=
  match m with
  | .xy => ⟨p.y, p.x, p.z⟩
  | .yz => ⟨p.x, p.z, p.y⟩
  | .neg => ⟨-p.x, -p.y, p.z⟩

private structure Cell where
  v : Fin 4 → Grid
  n : Grid
  b : ℤ
  k : ℤ

private def turn (c : Cell) (m : Move) : Cell :=
  ⟨act m ∘ c.v, act m c.n, c.b, c.k⟩

private def valAt (c : Cell) (p : Grid) := dot c.n p + c.b

private def edge (e u w : Grid) : Prop :=
  0 < dot e e ∧ dot u e * dot w e < dot u w * dot e e

private instance instDecidableEdge (e u w : Grid) : Decidable (edge e u w) := by
  unfold edge
  infer_instance

private abbrev Four := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def orders : List Four :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1),
   (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2),
   (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0),
   (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1),
   (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private def angle (v : Fin 4 → Grid) (a b c d : Fin 4) :=
  edge (diff (v a) (v b)) (diff (v c) (v b)) (diff (v d) (v b))

private def anglesOK (c : Cell) : Bool :=
  orders.all fun (a, b, i, j) => decide (edge (diff (c.v a) (c.v b))
    (diff (c.v i) (c.v b)) (diff (c.v j) (c.v b)))

private def allFour (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

private def below (c : Cell) (p : Grid) : Bool :=
  decide (valAt c p ≤ c.k * dot p p)

private inductive Side
  | wall (a : Grid)
  | next (i : ℕ) (ms : List Move)

private def sample (l : List Grid) (i : ℕ) := l[i]?.getD ⟨0, 0, 0⟩

private def make (l : List Grid) (a b c d : ℕ) (n : Grid) (t k : ℤ) : Cell :=
  ⟨![sample l a, sample l b, sample l c, sample l d], n, t, k⟩

private def lookup (l : List Cell) (i : ℕ) : Cell :=
  l[i]?.getD (make [] 0 0 0 0 ⟨0, 0, 0⟩ 0 0)

private def delta (c d : Cell) (p : Grid) := d.k * valAt c p - c.k * valAt d p

private def isolates (c : Cell) (i : Fin 4) (f : Grid → ℤ) : Bool :=
  allFour fun j => if i = j then decide (0 < f (c.v j)) else decide (f (c.v j) = 0)

private def sideOK (l : List Cell) (c : Cell) (i : Fin 4) : Side → Bool
  | .wall a => isolates c i (fun p => dot a p + bound a)
  | .next r ms => decide (r < l.length) && isolates c i (delta c (ms.foldl turn (lookup l r)))

private def verify (ps : List Grid) (l : List Cell) (c : Cell) (s : Fin 4 → Side) : Bool :=
  decide (0 < c.k) && anglesOK c && ps.all (below c) &&
  allFour fun i => ps.contains (c.v i) &&
    decide (valAt c (c.v i) = c.k * dot (c.v i) (c.v i)) &&
    sideOK l c i (s i)

-- Coordinates in thousandths, before translating and scaling to the unit cube.
private def points : List Grid :=
  [⟨-1000, -1000, -1000⟩, ⟨-240, -1000, -240⟩, ⟨-1000, -1000, 0⟩,
   ⟨-347, -1000, 347⟩, ⟨-1000, -1000, 1000⟩, ⟨-517, -517, -230⟩,
   ⟨-559, -559, 357⟩, ⟨-122, -624, 122⟩, ⟨-399, -598, 52⟩,
   ⟨-152, -472, -152⟩, ⟨-270, -523, 270⟩, ⟨-254, -254, -254⟩,
   ⟨-336, -336, 336⟩, ⟨-325, -325, -20⟩, ⟨-376, -376, 180⟩,
   ⟨0, -388, 0⟩, ⟨-210, -398, 99⟩, ⟨-224, -316, 224⟩,
   ⟨-127, -269, 127⟩, ⟨-158, -263, -27⟩, ⟨-200, -200, 200⟩,
   ⟨-258, -258, 115⟩, ⟨-115, -115, -115⟩, ⟨0, -214, 0⟩,
   ⟨-150, -150, 61⟩, ⟨0, 0, 0⟩, ⟨-1000, 1000, 1000⟩,
   ⟨-240, 1000, 240⟩, ⟨-1000, 1000, 0⟩, ⟨-347, 1000, -347⟩,
   ⟨-1000, 1000, -1000⟩, ⟨-517, 517, 230⟩, ⟨-559, 559, -357⟩,
   ⟨-122, 624, -122⟩, ⟨-399, 598, -52⟩, ⟨-152, 472, 152⟩,
   ⟨-270, 523, -270⟩, ⟨-254, 254, 254⟩, ⟨-336, 336, -336⟩,
   ⟨-325, 325, 20⟩, ⟨-376, 376, -180⟩, ⟨0, 388, 0⟩,
   ⟨-210, 398, -99⟩, ⟨-224, 316, -224⟩, ⟨-127, 269, -127⟩,
   ⟨-158, 263, 27⟩, ⟨-200, 200, -200⟩, ⟨-258, 258, -115⟩,
   ⟨-115, 115, 115⟩, ⟨0, 214, 0⟩, ⟨-150, 150, -61⟩,
   ⟨1000, -1000, 1000⟩, ⟨240, -1000, 240⟩, ⟨1000, -1000, 0⟩,
   ⟨347, -1000, -347⟩, ⟨1000, -1000, -1000⟩, ⟨517, -517, 230⟩,
   ⟨559, -559, -357⟩, ⟨122, -624, -122⟩, ⟨399, -598, -52⟩,
   ⟨152, -472, 152⟩, ⟨270, -523, -270⟩, ⟨254, -254, 254⟩,
   ⟨336, -336, -336⟩, ⟨325, -325, 20⟩, ⟨376, -376, -180⟩,
   ⟨210, -398, -99⟩, ⟨224, -316, -224⟩, ⟨127, -269, -127⟩,
   ⟨158, -263, 27⟩, ⟨200, -200, -200⟩, ⟨258, -258, -115⟩,
   ⟨115, -115, 115⟩, ⟨150, -150, -61⟩, ⟨1000, 1000, -1000⟩,
   ⟨240, 1000, -240⟩, ⟨1000, 1000, 0⟩, ⟨347, 1000, 347⟩,
   ⟨1000, 1000, 1000⟩, ⟨517, 517, -230⟩, ⟨559, 559, 357⟩,
   ⟨122, 624, 122⟩, ⟨399, 598, 52⟩, ⟨152, 472, -152⟩,
   ⟨270, 523, 270⟩, ⟨254, 254, -254⟩, ⟨336, 336, 336⟩,
   ⟨325, 325, -20⟩, ⟨376, 376, 180⟩, ⟨210, 398, 99⟩,
   ⟨224, 316, 224⟩, ⟨127, 269, 127⟩, ⟨158, 263, -27⟩,
   ⟨200, 200, 200⟩, ⟨258, 258, 115⟩, ⟨115, 115, -115⟩,
   ⟨150, 150, 61⟩, ⟨-240, -240, -1000⟩, ⟨-1000, 0, -1000⟩,
   ⟨-347, 347, -1000⟩, ⟨-517, -230, -517⟩, ⟨-559, 357, -559⟩,
   ⟨-122, 122, -624⟩, ⟨-399, 52, -598⟩, ⟨-152, -152, -472⟩,
   ⟨-270, 270, -523⟩, ⟨-325, -20, -325⟩, ⟨-376, 180, -376⟩,
   ⟨0, 0, -388⟩, ⟨-210, 99, -398⟩, ⟨-224, 224, -316⟩,
   ⟨-127, 127, -269⟩, ⟨-158, -27, -263⟩, ⟨-258, 115, -258⟩,
   ⟨0, 0, -214⟩, ⟨-150, 61, -150⟩, ⟨-240, 240, 1000⟩,
   ⟨-1000, 0, 1000⟩, ⟨-347, -347, 1000⟩, ⟨-517, 230, 517⟩,
   ⟨-559, -357, 559⟩, ⟨-122, -122, 624⟩, ⟨-399, -52, 598⟩,
   ⟨-152, 152, 472⟩, ⟨-270, -270, 523⟩, ⟨-325, 20, 325⟩,
   ⟨-376, -180, 376⟩, ⟨0, 0, 388⟩, ⟨-210, -99, 398⟩,
   ⟨-224, -224, 316⟩, ⟨-127, -127, 269⟩, ⟨-158, 27, 263⟩,
   ⟨-258, -115, 258⟩, ⟨0, 0, 214⟩, ⟨-150, -61, 150⟩,
   ⟨240, -240, 1000⟩, ⟨1000, 0, 1000⟩, ⟨347, 347, 1000⟩,
   ⟨517, -230, 517⟩, ⟨559, 357, 559⟩, ⟨122, 122, 624⟩,
   ⟨399, 52, 598⟩, ⟨152, -152, 472⟩, ⟨270, 270, 523⟩,
   ⟨325, -20, 325⟩, ⟨376, 180, 376⟩, ⟨210, 99, 398⟩,
   ⟨224, 224, 316⟩, ⟨127, 127, 269⟩, ⟨158, -27, 263⟩,
   ⟨258, 115, 258⟩, ⟨150, 61, 150⟩, ⟨240, 240, -1000⟩,
   ⟨1000, 0, -1000⟩, ⟨347, -347, -1000⟩, ⟨517, 230, -517⟩,
   ⟨559, -357, -559⟩, ⟨122, -122, -624⟩, ⟨399, -52, -598⟩,
   ⟨152, 152, -472⟩, ⟨270, -270, -523⟩, ⟨325, 20, -325⟩,
   ⟨376, -180, -376⟩, ⟨210, -99, -398⟩, ⟨224, -224, -316⟩,
   ⟨127, -127, -269⟩, ⟨158, 27, -263⟩, ⟨258, -115, -258⟩,
   ⟨150, -61, -150⟩, ⟨-1000, -240, -240⟩, ⟨-1000, 347, -347⟩,
   ⟨-624, 122, -122⟩, ⟨-598, 52, -399⟩, ⟨-472, -152, -152⟩,
   ⟨-523, 270, -270⟩, ⟨-388, 0, 0⟩, ⟨-398, 99, -210⟩,
   ⟨-316, 224, -224⟩, ⟨-269, 127, -127⟩, ⟨-263, -27, -158⟩,
   ⟨-214, 0, 0⟩, ⟨-1000, 240, 240⟩, ⟨-1000, -347, 347⟩,
   ⟨-624, -122, 122⟩, ⟨-598, -52, 399⟩, ⟨-472, 152, 152⟩,
   ⟨-523, -270, 270⟩, ⟨-398, -99, 210⟩, ⟨-316, -224, 224⟩,
   ⟨-269, -127, 127⟩, ⟨-263, 27, 158⟩, ⟨1000, -240, 240⟩,
   ⟨1000, 347, 347⟩, ⟨624, 122, 122⟩, ⟨598, 52, 399⟩,
   ⟨472, -152, 152⟩, ⟨523, 270, 270⟩, ⟨388, 0, 0⟩,
   ⟨398, 99, 210⟩, ⟨316, 224, 224⟩, ⟨269, 127, 127⟩,
   ⟨263, -27, 158⟩, ⟨214, 0, 0⟩, ⟨1000, 240, -240⟩,
   ⟨1000, -347, -347⟩, ⟨624, -122, -122⟩, ⟨598, -52, -399⟩,
   ⟨472, 152, -152⟩, ⟨523, -270, -270⟩, ⟨398, -99, -210⟩,
   ⟨316, -224, -224⟩, ⟨269, -127, -127⟩, ⟨263, 27, -158⟩,
   ⟨-598, -399, 52⟩, ⟨-398, -210, 99⟩, ⟨-263, -158, -27⟩,
   ⟨-598, 399, -52⟩, ⟨-398, 210, -99⟩, ⟨-263, 158, 27⟩,
   ⟨598, -399, -52⟩, ⟨398, -210, -99⟩, ⟨263, -158, 27⟩,
   ⟨598, 399, 52⟩, ⟨398, 210, 99⟩, ⟨263, 158, -27⟩,
   ⟨0, -1000, -1000⟩, ⟨-230, -517, -517⟩, ⟨357, -559, -559⟩,
   ⟨52, -399, -598⟩, ⟨-20, -325, -325⟩, ⟨180, -376, -376⟩,
   ⟨99, -210, -398⟩, ⟨-27, -158, -263⟩, ⟨115, -258, -258⟩,
   ⟨61, -150, -150⟩, ⟨0, 1000, 1000⟩, ⟨-230, 517, 517⟩,
   ⟨357, 559, 559⟩, ⟨52, 399, 598⟩, ⟨-20, 325, 325⟩,
   ⟨180, 376, 376⟩, ⟨99, 210, 398⟩, ⟨-27, 158, 263⟩,
   ⟨115, 258, 258⟩, ⟨61, 150, 150⟩, ⟨0, -1000, 1000⟩,
   ⟨230, -517, 517⟩, ⟨-357, -559, 559⟩, ⟨-52, -399, 598⟩,
   ⟨20, -325, 325⟩, ⟨-180, -376, 376⟩, ⟨-99, -210, 398⟩,
   ⟨27, -158, 263⟩, ⟨-115, -258, 258⟩, ⟨-61, -150, 150⟩,
   ⟨0, 1000, -1000⟩, ⟨230, 517, -517⟩, ⟨-357, 559, -559⟩,
   ⟨-52, 399, -598⟩, ⟨20, 325, -325⟩, ⟨-180, 376, -376⟩,
   ⟨-99, 210, -398⟩, ⟨27, 158, -263⟩, ⟨-115, 258, -258⟩,
   ⟨-61, 150, -150⟩, ⟨52, -598, -399⟩, ⟨99, -398, -210⟩,
   ⟨-27, -263, -158⟩, ⟨52, 598, 399⟩, ⟨99, 398, 210⟩,
   ⟨-27, 263, 158⟩, ⟨-52, -598, 399⟩, ⟨-99, -398, 210⟩,
   ⟨27, -263, 158⟩, ⟨-52, 598, -399⟩, ⟨-99, 398, -210⟩,
   ⟨27, 263, -158⟩]

-- Each row gives four vertex indices and the coefficients of a supporting plane.
private def seeds : List Cell :=
  [make points 0 1 2 5 ⟨-4440, -5762, -3000⟩ (-4202000) 3,
   make points 0 1 5 226 ⟨-85560, -122686, -85560⟩ (-86806000) 69,
   make points 1 5 9 226 ⟨-369549, -905729, -369549⟩ (-367154120) 642,
   make points 5 9 11 226 ⟨-33017484, -49196418, -33017484⟩ (-19034534448) 52877,
   make points 9 11 226 229 ⟨-309442720, -676652601, -546616359⟩ (-234888430400) 797840,
   make points 9 11 229 267 ⟨-1221179960, -3111352674, -2070809136⟩ (-747801857200) 4539685,
   make points 11 229 232 267 ⟨-6219269, -13600839, -13600839⟩ (-3399382330) 26296,
   make points 229 232 233 267 ⟨13143, -306103, -306103⟩ (-71502440) 601,
   make points 232 233 234 267 ⟨34204, -205245, -205245⟩ (-40614911) 473,
   make points 165 232 233 234 ⟨5054744, -15663085, -20141855⟩ (-3613163821) 42403,
   make points 70 165 233 234 ⟨2468812, -4040537, -4481025⟩ (-903034800) 10792,
   make points 70 165 168 234 ⟨5687301, -5687301, -7499725⟩ (-1333945400) 20341,
   make points 167 209 211 212 ⟨415312500, -78387303, -257218660⟩ (-83682811867) 675386,
   make points 197 209 211 212 ⟨3214777449, -364891017, -1008110311⟩ (-564887137780) 4533203,
   make points 197 207 209 212 ⟨1592355246, 101415752, -549914459⟩ (-322002530840) 1965082,
   make points 197 205 207 209 ⟨1491129456, -23327443, -353672529⟩ (-355544304400) 1481387,
   make points 193 197 205 207 ⟨2551700, 168479, -168479⟩ (-652539952) 2242,
   make points 193 203 205 207 ⟨201473, 35045, -35045⟩ (-69973000) 133,
   make points 191 193 203 205 ⟨87007, 0, 0⟩ (-34592600) 47,
   make points 191 192 193 203 ⟨64214207, 5904046, 5904046⟩ (-27838613400) 32618,
   make points 191 192 193 194 ⟨29777665909, 1873612372, 9315887232⟩ (-12950715712200) 16690366,
   make points 192 193 194 196 ⟨42183446069, 11980616171, 16840729827⟩ (-18439872827748) 27195431,
   make points 139 192 194 196 ⟨53633602787, 19030350735, 28631822865⟩ (-25986859213562) 35609991,
   make points 139 145 194 196 ⟨5030618807, 2033413511, 4127177357⟩ (-2342060792892) 4655801,
   make points 86 139 145 196 ⟨64687729, 41778442, 58068124⟩ (-32155535664) 68287,
   make points 86 143 145 147 ⟨626797, 548958, 879844⟩ (-325575600) 1078,
   make points 143 147 240 241 ⟨9789549, 13105210, 20763261⟩ (-6800336924) 24421,
   make points 147 240 241 243 ⟨50768202, 96320243, 118916388⟩ (-36487627792) 170012,
   make points 239 240 241 243 ⟨169410889, 597248922, 673263068⟩ (-207742127220) 953395,
   make points 239 241 242 243 ⟨53516559, 406978105, 561817128⟩ (-126812699845) 883418,
   make points 37 48 242 270 ⟨-101063, 152603, 152603⟩ (-32160210) 367,
   make points 37 45 48 270 ⟨-108649, 160189, 108649⟩ (-29881830) 341,
   make points 45 48 50 218 ⟨-371536, 371536, 88971⟩ (-50296745) 1144,
   make points 46 47 177 178 ⟨-196125930, 142671008, -118967083⟩ (-48120844200) 361933,
   make points 46 110 113 177 ⟨-1862538, 1403677, -1862538⟩ (-585230600) 3671,
   make points 107 110 113 177 ⟨-3724629, 2164651, -3724629⟩ (-1286724956) 6041,
   make points 103 105 107 109 ⟨-5248009489, 2149606687, -8397872235⟩ (-2880862032668) 8367133,
   make points 102 103 105 109 ⟨-5851240687, 2537011921, -12271180869⟩ (-3985903047416) 11200639,
   make points 152 157 158 159 ⟨53353369, 27648457, -179058493⟩ (-64508766440) 120149,
   make points 157 158 159 163 ⟨927811755, 19144331, -2197921435⟩ (-642117932696) 2004663,
   make points 158 159 161 163 ⟨6759890709, 755548405, -11989177625⟩ (-3551866601800) 12079809,
   make points 158 161 162 163 ⟨5411450251, -863458597, -7188006939⟩ (-2410430753060) 7876795,
   make points 167 209 210 211 ⟨324944084, -141323599, -202179682⟩ (-77852329728) 508345,
   make points 209 210 211 220 ⟨15633689, -7269739, -7269739⟩ (-3704221068) 22441,
   make points 60 62 69 273 ⟨11096272, -22250178, 11096272⟩ (-4651884016) 34289,
   make points 60 249 272 273 ⟨585414169, -5376519887, 2768539623⟩ (-1224282786280) 6778029,
   make points 12 17 129 250 ⟨-886572, -1185428, 1185428⟩ (-468939072) 1847,
   make points 12 17 129 188 ⟨-34620, -34620, 34620⟩ (-14236992) 61,
   make points 32 101 170 174 ⟨-128792618, 64653255, -64653255⟩ (-65829929498) 86904,
   make points 32 38 101 174 ⟨-3376720, 2699239, -2699239⟩ (-1792863072) 3412,
   make points 32 38 101 257 ⟨-413723, 413723, -413723⟩ (-258865488) 467,
   make points 95 168 202 212 ⟨410101871, 66128071, -224672551⟩ (-34207087870) 1169419,
   make points 168 202 211 212 ⟨430346449, -76926751, -170598325⟩ (-49192951042) 936789,
   make points 73 168 202 211 ⟨11668703, -3925547, -3925547⟩ (-1221180086) 27861,
   make points 1 9 226 265 ⟨-229866051, -829530409, -353143863⟩ (-324618498760) 578223,
   make points 9 226 229 265 ⟨-852383962, -3613485353, -2523702921⟩ (-1247238516640) 3611601,
   make points 104 108 112 232 ⟨-2532178, -2532178, -9710052⟩ (-1752468736) 13385,
   make points 108 112 114 232 ⟨-19568, -19568, -111370⟩ (-15360920) 185,
   make points 108 111 112 114 ⟨-3179387, 1577518, -14143990⟩ (-1950836840) 23495,
   make points 41 42 44 275 ⟨-6890309, 29878119, -6890309⟩ (-5674674988) 39311,
   make points 33 41 42 275 ⟨-2972399, 16981929, -2972399⟩ (-3936252628) 17621,
   make points 27 28 31 34 ⟨-50496246, 73263700, 9732099⟩ (-42291946000) 40734,
   make points 17 20 129 188 ⟨-20052, -20052, 20052⟩ (-7111200) 41,
   make points 56 62 138 246 ⟨196965, -196965, 196965⟩ (-101506782) 251,
   make points 51 56 138 246 ⟨172323, -172323, 172323⟩ (-144969000) 124,
   make points 136 138 141 194 ⟨8999219, -291190, 8999219⟩ (-5784438000) 6107,
   make points 136 139 141 194 ⟨22079079, 2593395, 22079079⟩ (-14424158000) 14867,
   make points 139 141 145 194 ⟨30713447, 10777931, 30713447⟩ (-15559603932) 30071,
   make points 193 196 198 223 ⟨61236369, 20932549, 20932549⟩ (-18031659548) 60331,
   make points 8 13 14 213 ⟨-6764957, -6764957, 564197⟩ (-2744169060) 7757,
   make points 5 8 13 213 ⟨-15285001, -15285001, -2032410⟩ (-6430126400) 16753,
   make points 28 29 32 34 ⟨-6860361915, 9091333643, -1534132551⟩ (-5552417558000) 5199639,
   make points 27 28 29 34 ⟨-4916754264, 8211805873, -8000604⟩ (-4677716137000) 4225422,
   make points 174 176 177 217 ⟨-1372641, 672341, -672341⟩ (-418834892) 1579,
   make points 46 50 115 264 ⟨-71279, 71279, -71279⟩ (-14087400) 239,
   make points 25 50 115 264 ⟨-48721, 48721, -48721⟩ (0) 361,
   make points 25 49 50 264 ⟨-16621, 45154, -16621⟩ (0) 211,
   make points 25 49 95 264 ⟨3029, 45154, -24612⟩ (0) 211,
   make points 78 80 139 192 ⟨787441, 594027, 594027⟩ (-652495000) 441,
   make points 78 136 139 192 ⟨40835, 21000, 35574⟩ (-34409000) 21,
   make points 72 201 202 221 ⟨2483513, -911521, 911521⟩ (-260496850) 5917,
   make points 55 57 156 227 ⟨2247589, -2247589, -2247589⟩ (-2167767000) 1525]

-- Opposite each vertex is a cube wall or a transformed seed.
private def sides : List (Fin 4 → Side) :=
  [![.next 61 [.yz, .neg, .yz, .neg],
      .next 0 [.xy],
      .next 1 [.xy, .yz, .xy],
      .wall ⟨0, 1, 0⟩],
   ![.next 2 [.xy, .yz, .xy],
      .next 64 [.yz, .xy, .neg, .yz],
      .next 0 [.xy, .yz, .xy],
      .next 0 []],
   ![.next 3 [.xy, .yz, .xy],
      .next 54 [],
      .next 1 [.xy, .yz, .xy],
      .next 54 [.xy, .yz, .xy]],
   ![.next 4 [],
      .next 63 [.yz, .xy, .neg, .yz],
      .next 2 [.xy, .yz, .xy],
      .next 4 [.xy, .yz, .xy]],
   ![.next 4 [.yz],
      .next 55 [],
      .next 5 [],
      .next 3 [.xy, .yz, .xy]],
   ![.next 6 [.yz],
      .next 45 [.yz, .neg, .yz],
      .next 44 [.yz, .xy, .neg, .yz],
      .next 4 []],
   ![.next 7 [.yz],
      .next 30 [.neg, .yz, .neg],
      .next 5 [],
      .next 5 [.yz]],
   ![.next 8 [.yz],
      .next 29 [.neg, .yz, .neg],
      .next 6 [.yz],
      .next 29 [.yz, .neg, .yz, .neg]],
   ![.next 9 [.yz],
      .next 32 [.xy, .yz, .xy, .neg],
      .next 7 [.yz],
      .next 9 []],
   ![.next 8 [.yz],
      .next 10 [],
      .next 52 [.xy, .neg, .yz],
      .next 12 [.xy, .neg, .yz]],
   ![.next 9 [],
      .next 10 [.yz],
      .next 11 [.xy, .neg],
      .next 33 [.xy, .yz, .xy, .neg]],
   ![.next 53 [.yz, .xy, .neg, .yz],
      .next 74 [.xy, .yz, .xy, .neg],
      .next 10 [],
      .next 10 [.xy, .neg]],
   ![.next 13 [],
      .next 9 [.yz, .xy, .neg],
      .next 29 [.neg, .yz, .xy],
      .next 42 []],
   ![.next 12 [],
      .next 58 [.xy, .yz, .xy, .neg],
      .next 14 [],
      .next 59 [.xy]],
   ![.next 45 [.xy, .yz, .neg, .yz],
      .next 13 [],
      .next 56 [.xy, .yz, .xy, .neg],
      .next 15 []],
   ![.next 39 [.yz, .xy, .neg, .yz],
      .next 14 [],
      .next 60 [.xy],
      .next 16 [.neg, .yz, .neg]],
   ![.next 15 [],
      .next 17 [.neg, .yz, .neg],
      .next 15 [.neg, .yz, .neg],
      .next 16 [.yz]],
   ![.next 38 [.yz, .xy, .neg, .yz],
      .next 16 [.neg, .yz, .neg],
      .next 38 [.neg, .yz, .xy, .neg],
      .next 18 [.neg, .yz, .neg]],
   ![.next 17 [.neg, .yz, .neg],
      .next 19 [.neg, .yz, .neg],
      .next 17 [.yz],
      .next 19 [.yz]],
   ![.next 20 [.yz],
      .next 18 [.neg, .yz, .neg],
      .wall ⟨-1, 0, 0⟩,
      .next 20 []],
   ![.next 21 [],
      .next 38 [.xy, .yz, .xy, .neg],
      .next 72 [.xy, .neg, .yz, .neg],
      .next 19 [.yz]],
   ![.next 37 [.yz, .xy, .neg, .yz],
      .next 22 [],
      .next 21 [.yz],
      .next 20 []],
   ![.next 21 [],
      .next 23 [],
      .next 48 [.yz, .neg],
      .next 71 [.xy, .neg, .yz, .neg]],
   ![.next 36 [.yz, .xy, .neg, .yz],
      .next 22 [],
      .next 24 [],
      .next 67 [.xy, .yz, .xy]],
   ![.next 23 [],
      .next 25 [.xy, .yz, .xy],
      .next 49 [.yz, .neg],
      .next 24 [.xy, .yz, .xy]],
   ![.next 26 [.xy],
      .next 46 [.neg, .yz, .xy],
      .next 25 [.xy],
      .next 24 [.xy, .yz, .xy]],
   ![.next 27 [],
      .next 36 [.yz, .neg, .yz, .xy],
      .next 73 [.yz, .xy, .neg, .yz],
      .next 25 [.xy]],
   ![.next 28 [],
      .next 42 [.xy, .yz, .neg],
      .next 35 [.yz, .neg, .yz, .xy],
      .next 26 []],
   ![.next 27 [],
      .next 29 [],
      .next 28 [.yz],
      .next 41 [.xy, .yz, .neg, .yz]],
   ![.next 12 [.xy, .yz, .neg],
      .next 7 [.neg, .yz, .neg],
      .next 28 [],
      .next 45 [.neg, .yz]],
   ![.next 32 [.yz, .xy, .neg, .yz],
      .next 6 [.neg, .yz, .neg],
      .next 31 [.yz, .xy, .neg, .yz],
      .next 31 [.yz, .xy, .neg]],
   ![.next 80 [.neg, .yz, .xy, .neg],
      .next 30 [.yz],
      .next 44 [.xy, .yz, .xy, .neg],
      .next 30 [.yz, .xy, .neg, .yz]],
   ![.next 51 [.yz, .neg],
      .next 8 [.xy, .neg, .yz, .xy],
      .next 30 [.yz, .xy, .neg, .yz],
      .next 51 [.yz, .xy]],
   ![.next 42 [.yz, .neg],
      .next 33 [.neg, .yz, .neg],
      .next 10 [.xy, .neg, .yz, .xy],
      .next 34 [.neg, .yz, .xy]],
   ![.next 35 [.xy, .yz, .xy],
      .next 33 [.neg, .yz, .neg],
      .next 62 [.xy, .yz, .xy, .neg],
      .next 33 [.xy, .yz, .neg]],
   ![.next 34 [.xy, .yz, .xy],
      .next 27 [.neg, .yz, .xy, .neg],
      .next 46 [.yz, .xy, .neg],
      .next 27 [.xy, .yz, .neg, .yz]],
   ![.next 26 [.xy, .yz, .neg, .yz],
      .next 41 [.neg],
      .next 37 [],
      .next 23 [.yz, .xy, .neg, .yz]],
   ![.next 36 [],
      .next 68 [.yz, .xy, .neg, .yz],
      .next 39 [.neg],
      .next 21 [.yz, .xy, .neg, .yz]],
   ![.next 39 [],
      .next 54 [.yz, .xy, .neg],
      .next 17 [.yz, .xy, .neg, .yz],
      .next 20 [.xy, .neg, .yz, .xy]],
   ![.next 40 [],
      .next 15 [.yz, .xy, .neg, .yz],
      .next 37 [.neg],
      .next 38 []],
   ![.next 45 [.yz, .xy],
      .next 41 [],
      .next 39 [],
      .next 55 [.yz, .xy, .neg]],
   ![.next 28 [.yz, .neg, .yz, .xy],
      .next 36 [.neg],
      .next 40 [],
      .next 69 [.xy, .yz, .neg]],
   ![.next 43 [.yz],
      .next 33 [.neg, .yz],
      .next 12 [],
      .next 27 [.neg, .yz, .xy]],
   ![.next 42 [.yz],
      .next 59 [.xy],
      .next 73 [.neg, .yz],
      .next 42 []],
   ![.next 31 [.xy, .neg, .yz, .xy],
      .next 56 [.xy, .neg, .yz],
      .next 5 [.yz, .neg, .yz],
      .next 5 [.yz, .xy, .neg, .yz]],
   ![.next 29 [.yz, .neg],
      .next 14 [.yz, .neg, .yz, .xy],
      .next 5 [.yz, .neg, .yz],
      .next 40 [.xy, .yz]],
   ![.next 35 [.xy, .yz, .neg, .yz],
      .next 25 [.xy, .neg],
      .next 25 [.xy, .yz, .neg],
      .next 47 [.yz, .xy, .neg, .yz]],
   ![.next 62 [.yz, .xy, .neg, .yz],
      .next 46 [.neg, .yz, .xy, .neg],
      .next 46 [.yz, .xy, .neg, .yz],
      .next 46 [.neg, .yz, .neg]],
   ![.next 22 [.yz, .neg, .yz],
      .next 22 [.neg, .yz],
      .next 49 [.neg, .yz, .neg],
      .next 78 [.neg, .yz]],
   ![.next 24 [.yz, .neg, .yz],
      .next 48 [.neg, .yz, .neg],
      .next 24 [.neg, .yz],
      .next 50 [.xy, .yz, .xy]],
   ![.next 49 [.xy, .yz, .xy],
      .next 81 [.xy, .neg, .yz, .xy],
      .next 49 [.neg, .yz, .xy],
      .next 49 [.neg, .yz, .neg]],
   ![.next 52 [],
      .next 80 [.yz],
      .next 32 [.xy, .yz],
      .next 77 [.xy]],
   ![.next 58 [.xy, .yz, .xy, .neg],
      .next 9 [.yz, .xy, .neg],
      .next 51 [],
      .next 53 [.yz]],
   ![.next 52 [],
      .next 52 [.yz],
      .next 11 [.yz, .xy, .neg, .yz],
      .next 76 [.xy]],
   ![.next 55 [],
      .next 61 [.xy, .yz, .xy, .neg],
      .next 38 [.xy, .neg, .yz],
      .next 2 [.xy, .yz, .xy]],
   ![.next 70 [.xy, .yz, .xy],
      .next 40 [.xy, .neg, .yz],
      .next 54 [],
      .next 4 []],
   ![.next 57 [.xy],
      .next 44 [.yz, .xy, .neg],
      .next 14 [.xy, .neg, .yz],
      .next 14 [.xy, .neg, .yz, .xy]],
   ![.next 80 [.yz, .xy, .neg, .yz],
      .next 58 [.xy],
      .next 56 [.xy],
      .next 58 []],
   ![.next 52 [.xy, .neg, .yz, .xy],
      .next 57 [.xy],
      .next 58 [.xy, .neg],
      .next 13 [.xy, .neg, .yz, .xy]],
   ![.next 43 [.yz, .xy],
      .next 13 [.xy],
      .next 60 [.xy, .yz, .xy],
      .next 13 [.yz, .xy]],
   ![.next 59 [.xy, .yz, .xy],
      .next 68 [.neg, .yz, .xy, .neg],
      .next 15 [.xy],
      .next 15 [.yz, .xy]],
   ![.next 65 [.neg, .yz, .xy, .neg],
      .next 54 [.xy, .neg, .yz, .xy],
      .next 72 [],
      .next 0 [.yz, .neg, .yz, .neg]],
   ![.next 34 [.xy, .neg, .yz, .xy],
      .next 47 [.yz, .xy, .neg, .yz],
      .next 34 [.yz, .xy],
      .next 34 [.xy, .yz, .neg, .yz]],
   ![.next 3 [.neg, .yz, .xy, .neg],
      .next 64 [.xy, .yz, .xy],
      .next 3 [.yz, .xy, .neg, .yz],
      .next 3 [.xy, .yz, .neg, .yz]],
   ![.next 63 [.xy, .yz, .xy],
      .next 1 [.neg, .yz, .xy, .neg],
      .next 1 [.yz, .xy, .neg, .yz],
      .next 1 [.xy, .yz, .neg, .yz]],
   ![.next 70 [.xy, .neg, .yz],
      .next 66 [.xy, .yz, .xy],
      .next 61 [.xy, .neg, .yz, .neg],
      .next 61 [.yz, .neg]],
   ![.next 67 [.xy, .yz, .xy],
      .next 65 [.xy, .yz, .xy],
      .next 71 [.xy, .neg, .yz, .neg],
      .next 71 [.yz, .neg]],
   ![.next 69 [.xy, .neg, .yz],
      .next 23 [],
      .next 66 [.xy, .yz, .xy],
      .next 23 [.xy, .yz, .xy]],
   ![.next 73 [.yz, .neg],
      .next 60 [.yz, .neg, .yz, .xy],
      .next 37 [.yz, .xy, .neg],
      .next 37 [.yz, .xy, .neg, .yz]],
   ![.next 41 [.neg, .yz, .xy],
      .next 67 [.yz, .xy, .neg],
      .next 70 [.xy],
      .next 41 [.neg, .yz]],
   ![.next 69 [.xy],
      .next 55 [.xy, .yz],
      .next 65 [.yz, .xy, .neg],
      .next 55 [.xy, .yz, .xy]],
   ![.next 22 [.neg, .yz, .xy, .neg],
      .next 66 [.neg, .yz, .xy, .neg],
      .next 72 [],
      .next 79 [.neg, .yz, .xy, .neg]],
   ![.next 71 [],
      .next 20 [.neg, .yz, .xy, .neg],
      .next 61 [],
      .wall ⟨0, -1, 0⟩],
   ![.next 43 [.yz, .neg],
      .next 26 [.yz, .xy, .neg, .yz],
      .next 68 [.neg, .yz],
      .next 26 [.neg, .yz, .xy, .neg]],
   ![.next 75 [.xy, .yz, .xy],
      .next 11 [.xy],
      .next 11 [.xy, .neg, .yz, .neg],
      .next 11 [.xy, .neg, .yz, .xy]],
   ![.next 74 [.xy, .yz, .xy],
      .next 76 [.neg, .yz, .xy],
      .next 76 [.xy, .yz, .xy],
      .next 76 [.xy, .neg]],
   ![.next 53 [.yz, .xy],
      .next 75 [.xy, .yz, .xy],
      .next 77 [],
      .next 77 [.xy, .yz, .xy]],
   ![.next 51 [.xy],
      .next 77 [.neg, .yz, .neg],
      .next 76 [.xy, .yz, .xy],
      .next 77 [.yz, .xy, .neg, .yz]],
   ![.next 48 [.yz, .neg],
      .next 79 [],
      .next 79 [.yz],
      .next 81 [.xy, .yz, .xy, .neg]],
   ![.next 71 [.xy, .neg, .yz, .neg],
      .next 78 [.yz],
      .wall ⟨-1, 0, 0⟩,
      .next 79 [.xy, .yz, .xy]],
   ![.next 57 [.yz, .xy, .neg, .yz],
      .next 51 [.yz],
      .next 31 [.xy],
      .next 51 [.yz, .neg, .yz, .neg]],
   ![.next 50 [.xy, .yz, .xy, .neg],
      .next 78 [.xy, .neg, .yz, .xy],
      .next 78 [.neg, .yz, .xy],
      .next 78 [.neg, .yz, .neg]]]

private def checkRow (r : ℕ) : Bool :=
  verify points seeds (lookup seeds r) (sides[r]?.getD (fun _ => .wall ⟨0, 0, 0⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The kernel checks every vertex against all 82 supporting planes.
private theorem checked : (List.range 82).all checkRow = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Each of three permutations is checked against the full vertex list.
private theorem closedPoints : (points.all fun p => inside p &&
    points.contains (act .xy p) && points.contains (act .yz p) &&
    points.contains (act .neg p)) = true := by decide +kernel

private theorem allOrders : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
    b ≠ d → c ≠ d → (a, b, c, d) ∈ orders := by decide +kernel

private inductive InMesh : Cell → Prop
  | seed {i : ℕ} (h : i < seeds.length) : InMesh (lookup seeds i)
  | move {c : Cell} (hc : InMesh c) (m : Move) : InMesh (turn c m)

private theorem InMesh.moves {c : Cell} (hc : InMesh c) (ms : List Move) :
    InMesh (ms.foldl turn c) := by
  induction ms generalizing c with
  | nil => exact hc
  | cons m ms ih => exact ih (hc.move m)

private def SingleAt (v : Fin 4 → Grid) (i : Fin 4) (f : Grid → ℤ) : Prop :=
  0 < f (v i) ∧ ∀ j, i ≠ j → f (v j) = 0

private def Facet (c : Cell) (i : Fin 4) : Prop :=
  (∃ a, SingleAt c.v i (fun p => dot a p + bound a)) ∨
  ∃ d, InMesh d ∧ SingleAt c.v i (delta c d)

private structure Valid (c : Cell) : Prop where
  pos : 0 < c.k
  mem : ∀ i, c.v i ∈ points
  eq : ∀ i, valAt c (c.v i) = c.k * dot (c.v i) (c.v i)
  lower : ∀ p ∈ points, valAt c p ≤ c.k * dot p p
  angles : ∀ a b i j, (a, b, i, j) ∈ orders → angle c.v a b i j
  facet : ∀ i, Facet c i

private theorem four {f : Fin 4 → Bool} (h : allFour f = true) (i : Fin 4) : f i = true := by
  simp only [allFour, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem isolated {c : Cell} {i : Fin 4} {f : Grid → ℤ}
    (h : isolates c i f = true) : SingleAt c.v i f := by
  unfold isolates at h
  constructor
  · simpa using four h i
  · intro j hij
    simpa [hij] using four h j

private theorem facet_of_check {c : Cell} {i : Fin 4} {s : Side}
    (h : sideOK seeds c i s = true) : Facet c i := by
  cases s with
  | wall a => exact .inl ⟨a, isolated h⟩
  | next r ms =>
    simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr ⟨_, (InMesh.seed h.1).moves ms, isolated h.2⟩

private theorem valid_of_verify {c : Cell} {s : Fin 4 → Side}
    (h : verify points seeds c s = true) : Valid c := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hv := four h.2
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hv
  refine ⟨h.1.1.1, fun i => (hv i).1.1, fun i => (hv i).1.2, ?_, ?_,
    fun i => facet_of_check (hv i).2⟩
  · intro p hp
    exact of_decide_eq_true (h.1.2 p hp)
  · intro a b i j ho
    have hh := h.1.1.2
    unfold anglesOK at hh
    have ha := List.all_eq_true.mp hh (a, b, i, j) ho
    unfold angle
    exact of_decide_eq_true ha

private theorem point_info {p : Grid} (hp : p ∈ points) :
    (|p.x| ≤ 1000 ∧ |p.y| ≤ 1000 ∧ |p.z| ≤ 1000) ∧ ∀ m, act m p ∈ points := by
  have h := List.all_eq_true.mp closedPoints p hp
  simp only [Bool.and_eq_true, inside, decide_eq_true_eq, List.contains_iff_mem] at h
  refine ⟨h.1.1.1, ?_⟩
  rintro (_ | _ | _)
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem act_dot (m : Move) (a b : Grid) : dot (act m a) (act m b) = dot a b := by
  cases m <;> simp [dot, act, add_comm, add_left_comm, add_assoc]

private theorem act_diff (m : Move) (a b : Grid) :
    diff (act m a) (act m b) = act m (diff a b) := by
  cases m <;> simp [act, diff, sub_eq_add_neg, add_comm]

private theorem act_bound (m : Move) (a : Grid) : bound (act m a) = bound a := by
  cases m <;> simp [bound, act, add_comm, add_left_comm]

private theorem turn_val (c : Cell) (m : Move) (p : Grid) :
    valAt (turn c m) (act m p) = valAt c p := by
  simp [valAt, turn, act_dot]

private theorem Valid.turn_valid {c : Cell} (h : Valid c) (m : Move) : Valid (turn c m) := by
  refine ⟨h.pos, fun i => (point_info (h.mem i)).2 m, ?_, ?_, ?_, ?_⟩
  · intro i
    change valAt (turn c m) (act m (c.v i)) = c.k * dot (act m (c.v i)) (act m (c.v i))
    rw [turn_val, act_dot, h.eq]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ points, act m q = p :=
      ⟨_, (point_info hp).2 m, by cases m <;> simp [act]⟩
    rw [turn_val, act_dot]
    exact h.lower q hq
  · intro a b i j ho
    simpa only [turn, angle, edge, Function.comp_apply, act_diff, act_dot]
      using h.angles a b i j ho
  · intro i
    rcases h.facet i with ⟨a, ha⟩ | ⟨d, hd, hs⟩
    · left
      refine ⟨act m a, ?_⟩
      simpa only [SingleAt, turn, Function.comp_apply, act_dot, act_bound] using ha
    · right
      refine ⟨_, hd.move m, ?_⟩
      simpa only [SingleAt, delta, valAt, turn, Function.comp_apply, act_dot] using hs

private theorem InMesh.valid {c : Cell} (hc : InMesh c) : Valid c := by
  induction hc with
  | seed hi =>
    rw [show seeds.length = 82 by decide +kernel] at hi
    exact valid_of_verify (List.all_eq_true.mp checked _ (List.mem_range.mpr hi))
  | move _ m ih => exact ih.turn_valid m

noncomputable section

private def pt (p : Grid) : Point3 :=
  WithLp.toLp 2 ![((p.x : ℝ) + 1000) / 2000, ((p.y : ℝ) + 1000) / 2000,
    ((p.z : ℝ) + 1000) / 2000]

private def verts (c : Cell) := pt ∘ c.v

private theorem pt_mem {p : Grid} (hp : p ∈ points) : pt p ∈ stdCube := by
  have aux (a : ℤ) (ha : |a| ≤ 1000) :
      0 ≤ ((a : ℝ) + 1000) / 2000 ∧ ((a : ℝ) + 1000) / 2000 ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    have hl' : (-1000 : ℝ) ≤ a := by exact_mod_cast hl
    have hu' : (a : ℝ) ≤ 1000 := by exact_mod_cast hu
    constructor <;> linarith
  obtain ⟨hx, hy, hz⟩ := (point_info hp).1
  intro i
  fin_cases i
  · exact aux _ hx
  · exact aux _ hy
  · exact aux _ hz

private theorem grid_inner (a b c d : Grid) :
    inner ℝ (pt a - pt b) (pt c - pt d) =
      (dot (diff a b) (diff c d) : ℝ) / 4000000 := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_succ, dot, diff]
  ring

private theorem project_pos {e u w : Point3} (h : 0 < inner ℝ e e)
    (hlt : inner ℝ u e * inner ℝ w e < inner ℝ u w * inner ℝ e e) :
    0 < inner ℝ (vecOrth e u) (vecOrth e w) := by
  have he : inner ℝ e e ≠ 0 := h.ne'
  rw [vecOrth, vecOrth, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm w e]
  field_simp
  nlinarith

private theorem angle_pos {a b c d : Grid}
    (h : edge (diff a b) (diff c b) (diff d b)) :
    0 < inner ℝ (vecOrth (pt a - pt b) (pt c - pt b))
      (vecOrth (pt a - pt b) (pt d - pt b)) := by
  have h₁ : (0 : ℝ) < dot (diff a b) (diff a b) := by exact_mod_cast h.1
  have h₂ : (dot (diff c b) (diff a b) : ℝ) * dot (diff d b) (diff a b) <
      (dot (diff c b) (diff d b) : ℝ) * dot (diff a b) (diff a b) := by
    exact_mod_cast h.2
  apply project_pos
  · rw [grid_inner]
    positivity
  · simp only [grid_inner]
    linarith

private abbrev Form := Point3 →ᵃ[ℝ] ℝ

private def plane (a : Grid) (t : ℤ) : Form :=
  (2000 * (a.x : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).toLinearMap.toAffineMap +
  (2000 * (a.y : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).toLinearMap.toAffineMap +
  (2000 * (a.z : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).toLinearMap.toAffineMap +
  AffineMap.const ℝ Point3 ((t : ℝ) - 1000 * (a.x + a.y + a.z : ℝ))

private theorem plane_apply (a : Grid) (t : ℤ) (x : Point3) :
    plane a t x = (a.x : ℝ) * (2000 * x 0 - 1000) + (a.y : ℝ) * (2000 * x 1 - 1000) +
      (a.z : ℝ) * (2000 * x 2 - 1000) + t := by
  change 2000 * (a.x : ℝ) * x 0 + 2000 * (a.y : ℝ) * x 1 + 2000 * (a.z : ℝ) * x 2 +
    ((t : ℝ) - 1000 * (a.x + a.y + a.z : ℝ)) = _
  ring

private theorem plane_pt (a : Grid) (t : ℤ) (p : Grid) :
    plane a t (pt p) = ((dot a p + t : ℤ) : ℝ) := by
  rw [plane_apply]
  simp [pt, dot]
  ring

private theorem wall_nonneg (a : Grid) {x : Point3} (hx : x ∈ stdCube) :
    0 ≤ plane a (bound a) x := by
  have aux (i : Fin 3) (u : ℝ) : -(1000 * |u|) ≤ u * (2000 * x i - 1000) := by
    have hi : |2000 * x i - 1000| ≤ 1000 := by
      obtain ⟨hl, hu⟩ := hx i
      rw [abs_le]
      constructor <;> linarith
    apply (abs_le.mp ?_).1
    rw [abs_mul, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg u)
  rw [plane_apply, bound]
  push_cast
  linarith [aux 0 a.x, aux 1 a.y, aux 2 a.z]

private def height (c : Cell) : Form := (c.k : ℝ)⁻¹ • plane c.n c.b

private theorem height_pt (c : Cell) (p : Grid) :
    height c (pt p) = (valAt c p : ℝ) / c.k := by
  change (c.k : ℝ)⁻¹ * plane c.n c.b (pt p) = _
  rw [plane_pt, div_eq_inv_mul]
  rfl

private theorem InMesh.pos {c : Cell} (hc : InMesh c) : (0 : ℝ) < c.k := by
  exact_mod_cast hc.valid.pos

private theorem InMesh.height_eq {c : Cell} (hc : InMesh c) (i : Fin 4) :
    height c (verts c i) = (dot (c.v i) (c.v i) : ℝ) := by
  rw [show verts c i = pt (c.v i) from rfl, height_pt, hc.valid.eq, Int.cast_mul,
    mul_div_cancel_left₀ _ hc.pos.ne']

private theorem InMesh.height_le {c : Cell} (hc : InMesh c) {p : Grid} (hp : p ∈ points) :
    height c (pt p) ≤ (dot p p : ℝ) := by
  rw [height_pt, div_le_iff₀ hc.pos, mul_comm]
  exact_mod_cast hc.valid.lower p hp

-- On each cell, its plane must be highest among all the supporting planes.
private def Highest (c : Cell) (x : Point3) : Prop :=
  x ∈ stdCube ∧ ∀ d, InMesh d → height d x ≤ height c x

-- Each facet is witnessed by a cube wall or by the plane of the neighboring cell.
private theorem InMesh.facet_form {c : Cell} (hc : InMesh c) (i : Fin 4) :
    ∃ f : Form, 0 < f (verts c i) ∧ (∀ j, i ≠ j → f (verts c j) = 0) ∧
      ∀ x, Highest c x → 0 ≤ f x := by
  rcases hc.valid.facet i with ⟨a, hi, hj⟩ | ⟨d, hd, hi, hj⟩
  · refine ⟨plane a (bound a), ?_, ?_, fun _ hx => wall_nonneg a hx.1⟩
    · change 0 < plane a (bound a) (pt (c.v i))
      rw [plane_pt]
      exact_mod_cast hi
    · intro j hij
      change plane a (bound a) (pt (c.v j)) = 0
      rw [plane_pt]
      exact_mod_cast hj j hij
  · have eval (j : Fin 4) : (height c - height d) (verts c j) =
        (delta c d (c.v j) : ℝ) / ((c.k : ℝ) * d.k) := by
      change height c (pt (c.v j)) - height d (pt (c.v j)) = _
      rw [height_pt, height_pt, div_sub_div _ _ hc.pos.ne' hd.pos.ne']
      simp only [delta, Int.cast_sub, Int.cast_mul]
      ring
    refine ⟨height c - height d, ?_, ?_, fun x hx => sub_nonneg.mpr (hx.2 d hd)⟩
    · rw [eval]
      exact div_pos (by exact_mod_cast hi) (mul_pos hc.pos hd.pos)
    · intro j hij
      rw [eval, hj j hij, Int.cast_zero, zero_div]

private theorem InMesh.independent {c : Cell} (hc : InMesh c) :
    AffineIndependent ℝ (verts c) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro u v hu hv huv
  funext i
  obtain ⟨f, hi, hj, _⟩ := hc.facet_form i
  have eval (w : Fin 4 → ℝ) (hw : ∑ j, w j = 1) :
      f (Finset.univ.affineCombination ℝ (verts c) w) = w i * f (verts c i) := by
    rw [Finset.map_affineCombination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rfl
    · intro j _ hji
      rw [Function.comp_apply, hj j (Ne.symm hji), smul_zero]
  exact mul_right_cancel₀ hi.ne' (by rw [← eval u hu, ← eval v hv, huv])

private theorem InMesh.spans {c : Cell} (hc : InMesh c) :
    affineSpan ℝ (Set.range (verts c)) = ⊤ := by
  apply hc.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp [Point3]

private theorem InMesh.acute {c : Cell} (hc : InMesh c) : IsAcuteTetrahedron (verts c) := by
  refine ⟨hc.independent, ?_⟩
  intro a b i j hab hai haj hbi hbj hij
  exact angle_pos (hc.valid.angles a b i j (allOrders a b i j hab hai haj hbi hbj hij))

private theorem InMesh.hull_of_highest {c : Cell} (hc : InMesh c) {x : Point3}
    (hx : Highest c x) : x ∈ tetraHull (verts c) := by
  let b : AffineBasis (Fin 4) ℝ Point3 := ⟨verts c, hc.independent, hc.spans⟩
  change x ∈ convexHull ℝ (Set.range b)
  rw [b.convexHull_eq_nonneg_coord]
  intro i
  obtain ⟨f, hi, hj, h⟩ := hc.facet_form i
  have he : f = f (verts c i) • b.coord i := by
    apply AffineMap.ext_on hc.spans
    rintro _ ⟨j, rfl⟩
    change f (verts c j) = f (verts c i) * b.coord i (b j)
    rw [b.coord_apply]
    split
    · next hij => rw [hij, mul_one]
    · next hij => rw [hj j hij, mul_zero]
  have hfx := h x hx
  rw [he] at hfx
  exact nonneg_of_mul_nonneg_right hfx hi

private theorem form_combo (f : Form) (x y : Point3) {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have he := f.apply_lineMap x y b
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    sub_eq_iff_eq_add.mpr hab.symm, smul_eq_mul, smul_eq_mul] at he
  exact he

-- A nonnegative affine function vanishes precisely on the face spanned by its zero vertices.
private theorem hull_face {v : Fin 4 → Point3} (f : Form) (hv : ∀ i, 0 ≤ f (v i))
    {x : Point3} (hx : x ∈ tetraHull v) :
    0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ (v '' {i | f (v i) = 0})) := by
  let s := convexHull ℝ (v '' {i | f (v i) = 0})
  let t := {y : Point3 | 0 ≤ f y ∧ (f y = 0 → y ∈ s)}
  have hsub : Set.range v ⊆ t := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hv i, fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  have ht : Convex ℝ t := by
    apply convex_iff_forall_pos.mpr
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    have h₁ := mul_nonneg ha.le hy
    have h₂ := mul_nonneg hb.le hz
    refine ⟨by rw [form_combo f y z hab]; exact add_nonneg h₁ h₂, ?_⟩
    intro he
    rw [form_combo f y z hab] at he
    have hfy := (mul_eq_zero.mp (show a * f y = 0 by linarith)).resolve_left ha.ne'
    have hfz := (mul_eq_zero.mp (show b * f z = 0 by linarith)).resolve_left hb.ne'
    exact convex_convexHull ℝ _ (hy' hfy) (hz' hfz) ha.le hb.le hab
  exact convexHull_min hsub ht hx

private theorem cube_convex : Convex ℝ stdCube := by
  intro x hx y hy a b ha hb hab i
  change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
      (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

private theorem InMesh.vertices_in_cube {c : Cell} (hc : InMesh c) :
    Set.range (verts c) ⊆ stdCube := by
  rintro _ ⟨i, rfl⟩
  exact pt_mem (hc.valid.mem i)

private theorem InMesh.gap {c d : Cell} (hc : InMesh c) (hd : InMesh d) (i : Fin 4) :
    0 ≤ (height c - height d) (verts c i) := by
  change 0 ≤ height c (verts c i) - height d (verts c i)
  rw [hc.height_eq]
  exact sub_nonneg.mpr (hd.height_le (hc.valid.mem i))

private theorem InMesh.highest {c : Cell} (hc : InMesh c) {x : Point3}
    (hx : x ∈ tetraHull (verts c)) : Highest c x := by
  refine ⟨convexHull_min hc.vertices_in_cube cube_convex hx, ?_⟩
  intro d hd
  exact sub_nonneg.mp (hull_face _ (hc.gap hd) hx).1

private theorem InMesh.tie {c d : Cell} (hc : InMesh c) (hd : InMesh d) {x : Point3}
    (hx : x ∈ tetraHull (verts c) ∩ tetraHull (verts d)) : height c x = height d x :=
  le_antisymm ((hd.highest hx.2).2 c hc) ((hc.highest hx.1).2 d hd)

private theorem InMesh.inter_face {c d : Cell} (hc : InMesh c) (hd : InMesh d) :
    ∃ s : Set (Fin 4), tetraHull (verts c) ∩ tetraHull (verts d) =
      convexHull ℝ (verts c '' s) := by
  refine ⟨{i | (height c - height d) (verts c i) = 0}, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact (hull_face _ (hc.gap hd) hx.1).2 (sub_eq_zero.mpr (hc.tie hd hx))
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro _ ⟨i, hi, rfl⟩
    have hx : verts c i ∈ tetraHull (verts c) :=
      subset_convexHull ℝ _ (Set.mem_range_self i)
    have h := hc.highest hx
    change height c (verts c i) - height d (verts c i) = 0 at hi
    refine ⟨hx, hd.hull_of_highest ⟨h.1, ?_⟩⟩
    intro e he
    exact (h.2 e he).trans_eq (sub_eq_zero.mp hi)

-- If the interiors meet, the planes agree along a short segment in every direction.
private theorem InMesh.disjoint {c d : Cell} (hc : InMesh c) (hd : InMesh d)
    (hne : height c ≠ height d) :
    Disjoint (interior (tetraHull (verts c))) (interior (tetraHull (verts d))) := by
  refine Set.disjoint_left.mpr fun x hxc hxd => hne ?_
  have hx := hc.tie hd ⟨interior_subset hxc, interior_subset hxd⟩
  ext y
  have hcl : x ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x y)
  obtain ⟨_, hz, a, b, _, hb, hab, rfl⟩ := mem_closure_iff_nhds.mp hcl _
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hxc) (mem_interior_iff_mem_nhds.mp hxd))
  have he := hc.tie hd hz
  rw [form_combo _ _ _ hab, form_combo _ _ _ hab, hx] at he
  exact mul_left_cancel₀ hb.ne' (add_left_cancel he)

-- Several sequences of symmetries can produce the same plane. Keep one cell per plane.
private theorem enumerate_cells :
    ∃ (n : ℕ) (cells : Fin n → Cell), (∀ i, InMesh (cells i)) ∧
      Function.Injective (height ∘ cells) ∧
      ∀ d, InMesh d → ∃ i, height (cells i) = height d := by
  let Planes := {f : Form // ∃ c, InMesh c ∧ height c = f}
  let rep (p : Planes) : Cell := p.property.choose
  have hm (p : Planes) : InMesh (rep p) := p.property.choose_spec.1
  have he (p : Planes) : height (rep p) = p.val := p.property.choose_spec.2
  -- The four vertices determine a plane because they affinely span the space.
  let code (p : Planes) (i : Fin 4) : ↥points.toFinset :=
    ⟨(rep p).v i, List.mem_toFinset.mpr ((hm p).valid.mem i)⟩
  have hinj : Function.Injective code := by
    intro p q h
    apply Subtype.ext
    rw [← he p, ← he q]
    apply AffineMap.ext_on (hm p).spans
    rintro _ ⟨i, rfl⟩
    have hv : (rep p).v i = (rep q).v i := congrArg Subtype.val (congrFun h i)
    have hpt : verts (rep p) i = verts (rep q) i := congrArg pt hv
    rw [(hm p).height_eq, hpt, (hm q).height_eq, hv]
  have instFinitePlanes : Finite Planes := Finite.of_injective code hinj
  let instFintypePlanes : Fintype Planes := Fintype.ofFinite Planes
  let e := (Fintype.equivFin Planes).symm
  refine ⟨_, rep ∘ e, fun i => hm (e i), ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← he (e i), ← he (e j)]
    exact hij
  · intro d hd
    obtain ⟨i, hi⟩ := e.surjective ⟨height d, d, hd, rfl⟩
    exact ⟨i, (he (e i)).trans (congrArg Subtype.val hi)⟩

private theorem cover {n : ℕ} (cells : Fin n → Cell) (hm : ∀ i, InMesh (cells i))
    (hall : ∀ d, InMesh d → ∃ i, height (cells i) = height d) :
    (⋃ i, tetraHull (verts (cells i))) = stdCube := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ((hm i).highest hi).1
  · intro hx
    obtain ⟨j, _⟩ := hall _ (InMesh.seed (i := 0) (by decide +kernel))
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun k => height (cells k) x) ⟨j, Finset.mem_univ j⟩
    refine ⟨i, (hm i).hull_of_highest ⟨hx, ?_⟩⟩
    intro d hd
    obtain ⟨k, hk⟩ := hall d hd
    rw [← hk]
    exact hmax k (Finset.mem_univ k)

/--
Resolved true: Resolved affirmatively: Kopczyński, Pak and Przytycki (Acute triangulations of
polyhedra and R^n, Combinatorica 32 (2012), arXiv:0909.3706) construct a triangulation of the
3-cube into tetrahedra whose dihedral angles are all acute, and VanderZee, Hirani, Zharnitsky and
Guoy (A dihedral acute triangulation of the cube, Computational Geometry 43(5) (2010), 445-452,
doi:10.1016/j.comgeo.2009.09.001, arXiv:0905.3715) give another. Source: E. Kopczyński, I. Pak, P.
Przytycki, Acute triangulations of polyhedra and R^n, Combinatorica 32 (2012), arXiv:0909.3706,
https://arxiv.org/abs/0909.3706. Moved from `OpenConjectures/Geometry/AMR37Problem2`.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨n, cells, hm, hinj, hall⟩ := enumerate_cells
  refine ⟨n, fun i => verts (cells i), ?_, fun i => (hm i).acute⟩
  refine ⟨fun i => (hm i).independent, fun i _ hp => (hm i).vertices_in_cube hp,
    cover cells hm hall, ?_, ?_⟩
  · intro i j hij
    exact (hm i).disjoint (hm j) (fun h => hij (hinj h))
  · intro i j _
    obtain ⟨s, hs⟩ := (hm i).inter_face (hm j)
    obtain ⟨t, ht⟩ := (hm j).inter_face (hm i)
    exact ⟨s, t, hs, (Set.inter_comm _ _).trans ht⟩

end

end MathlibExt.Geometry.AMR37Problem2Wanted
