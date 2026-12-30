/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Gate

/-!
# Signal tiles

Each occupied side contributes six lanes to the main wheel and two to each of
the adjoining four-point wheels. The four-point wheel for the last gap starts
with lanes 0 and 1 of the first arm. The remaining two lanes come from the last
arm, even in the one-arm case.

The first point on each spoke is heavy. The spokes leave each wheel in order
along a horizontal line above it. To reach their final columns, the leftward
spokes shift from left to right and then the rightward ones from right to left.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Shape

/-- Size, index, horizontal offset and vertical offset of the fan for lane
`j` (zero through nine) on arm `a`. -/
def fan (m : Shape) (a : m.Arm) (j : ℕ) : ℕ × ℕ × ℤ × ℤ :=
  let c : ℤ := if m = wn then -45 else 0
  if 2 ≤ j ∧ j < 8 then (6 * m.arity, 6 * a.val + j - 2, c, 245)
  else if j < 2 ∧ a.val = 0 then (4, j, c, 365)
  else if 8 ≤ j ∧ a.val + 1 = m.arity then (4, j - 6, c, 365)
  else (4, if j < 2 then j + 2 else j - 8,
    if m = we then 0 else m.center a + (if j < 2 then -45 else 45), 119)

/-- Wheel point and end of its first outward excursion on the left half of
a fan, by fan size and zero-based index. A diagonal displacement means a
vertical step first, then a horizontal one. The unused entries default to zero. -/
def offsets : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ
  | 4, 0 => (-2, 5, -7, 5)
  | 4, 1 => (-2, 0, -2, -5)
  | 6, 0 => (-2, 8, -13, 13)
  | 6, 1 => (-3, 4, -8, 4)
  | 6, 2 => (-2, 0, -2, -5)
  | 12, 0 => (-2, 15, -27, 20)
  | 12, 1 => (-7, 15, -22, 15)
  | 12, 2 => (-7, 10, -17, 10)
  | 12, 3 => (-7, 5, -12, 5)
  | 12, 4 => (-7, 0, -7, -5)
  | 12, 5 => (-2, 0, -2, -5)
  | 18, 0 => (-2, 20, -42, 30)
  | 18, 1 => (-7, 20, -37, 25)
  | 18, 2 => (-12, 20, -32, 20)
  | 18, 3 => (-12, 15, -27, 15)
  | 18, 4 => (-12, 10, -22, 10)
  | 18, 5 => (-12, 5, -17, 5)
  | 18, 6 => (-12, 0, -12, -5)
  | 18, 7 => (-7, 0, -7, -5)
  | 18, 8 => (-2, 0, -2, -5)
  | _, _ => (0, 0, 0, 0)

/-- A spoke from a wheel to the boundary. The Boolean selects the odd lane
of the pair when true, the even lane otherwise. The slot number counts from
the opposite end of the arm to allow for reversal at the seam. -/
def spoke (m : Shape) (x : m.Slot) (odd : Bool) : Route :=
  let j := 8 - 2 * x.2.val + odd.toNat
  let (size, i, cx, cy) := m.fan x.1 j
  let (a, b, c, d) := offsets size (min i (size - 1 - i))
  let shift (u : ℤ) := cx + (if i < size / 2 then u else 1 - u)
  let u := shift a
  let v := shift c
  let t := m.center x.1 + 6 * (j : ℤ) - 27
  let h := cy - 10 - 3 * ((if i < size / 2 then i + 1 else size - i + size / 2 : ℕ) : ℤ)
  let elbow := if a = c ∨ b = d then [] else [(u, cy + d)]
  let move := if v = t then [] else [(v, h), (t, h)]
  Route.via ⟨(u, cy + b), 5⟩
    (elbow ++ [(v, cy + d), (v, cy - 10)] ++ move ++ [(t, 60)] ++ m.turns x.1 j)
    (m.port x.1 j)

/-- Adjacent wheel points have opposite parity. The odd one is paired with the
even one of the same slot or of its successor around the wheel. -/
def neighbors (m : Shape) (x y : m.Slot) (b c : Bool) : Bool :=
  b != c && (x == y || if b then wheels (finRotate m.arity) x == y
    else wheels (finRotate m.arity) y == x)

/-- Each spoke is a checked route. Its heavy initial point is within 400 units
of the center in both coordinates. -/
theorem spoke_check (m : Shape) : ∀ (x : m.Slot) (b : Bool),
    (m.spoke x b).check ∧ (m.spoke x b).first.pos.1.natAbs ≤ 400 ∧
      (m.spoke x b).first.pos.2.natAbs ≤ 400 := by
  cases m <;> decide +kernel

/-- Each ordered pair of distinct spokes passes the directed cross check with
exactly the initial contacts specified by the wheel permutation. -/
theorem spoke_cross (m : Shape) : ∀ (x y : m.Slot) (b c : Bool),
    (x, b) ≠ (y, c) → (m.spoke x b).cross (m.spoke y c) (m.neighbors x y b c) := by
  cases m <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Shape
