/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Runs
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Sector
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.OfFn

/-!
# Constraint tiles

Each side in use has ten lanes, numbered clockwise. A constraint joins an odd lane
to an even lane, following the slot permutation of the constraint. The depth of
a U-shaped connection grows with the difference of its two lane numbers across
all sides. This lets nested connections pass below the ones they surround.

A route stores its two endpoints separately. This makes it possible to check
strict separation of its interior from the boundary and to allow contacts between
initial points on signal wheels. The checks only compare runs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-- A tile path from one distinguished point to another, with the intervening
points given by a list of straight runs. -/
structure Route where
  /-- A wheel point or an incoming lane. -/
  first : Diamond
  /-- The runs strictly between the two endpoints. -/
  body : List Run
  /-- An outgoing lane. -/
  last : Diamond

namespace Route

/-- A single sample, encoded as a run. -/
def single (x : Diamond) : Run := ⟨x.pos, x.pos, x.rad⟩

/-- All runs after the first point, including the outgoing lane. -/
def rest (a : Route) : List Run := a.body ++ [single a.last]

/-- Full run list, including the two singletons at the ends. -/
def runs (a : Route) : List Run := single a.first :: a.rest

/-- The points in traversal order. -/
def points (a : Route) : List Diamond :=
  a.first :: (a.body.flatMap Run.points ++ [a.last])

/-- Check all contacts on one route and require its interior runs to have
unit radius and both coordinates strictly between -450 and 450. -/
def check (a : Route) : Bool :=
  Run.check a.runs && a.body.all fun r => r.rad == 1 &&
    r.start.1.natAbs < 450 && r.start.2.natAbs < 450 &&
    r.stop.1.natAbs < 450 && r.stop.2.natAbs < 450

/-- Check the prescribed contact or strict separation between initial points,
and strict separation of the rest of the first route from the entire second
route. Use both orders of a pair to test all points. -/
def cross (a b : Route) (meet : Bool) : Bool :=
  (if meet then decide (a.first.Tight b.first) else decide (a.first.Far b.first)) &&
    a.rest.all fun r => b.runs.all (r.apart ·)

variable {a b : Route} {x y : Diamond}

private theorem single_points (z : Diamond) : (single z).points = [z] := by
  simp [single, Run.points, rectilinearDist, List.ofFn_succ, Run.advance, Run.along]

private theorem expand (a : Route) : a.runs.flatMap Run.points = a.points := by
  simp [runs, rest, single_points, points]

/-- The check on one route certifies precisely the consecutive contacts. -/
theorem wire (h : a.check) : Wire a.points := by
  rw [← expand]
  exact Run.wire_of_check (Bool.and_eq_true_iff.mp h).1

/-- Every interior sample of a checked route has radius one and lies strictly
inside the tile. -/
theorem interior (h : a.check) (hx : x ∈ a.body.flatMap Run.points) :
    x.rad = 1 ∧ x.pos.1.natAbs < 450 ∧ x.pos.2.natAbs < 450 := by
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
  have ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
  have hv := Run.valid_of_check hc (r := r) (by simp [runs, rest, hr])
  obtain ⟨he, h₁, h₂⟩ := Run.contains_of_mem hv hx
  have hi := List.all_eq_true.mp hb r hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
  exact ⟨he.trans hi.1.1.1.1, by omega, by omega⟩

/-- The initial points obey the contact bit in a successful cross check. -/
theorem initial {meet : Bool} (h : a.cross b meet) :
    if meet then a.first.Tight b.first else a.first.Far b.first := by
  cases meet <;> simpa using (Bool.and_eq_true_iff.mp h).1

/-- For checked routes and a successful directed cross check, each point
after the initial one on the first route is strictly separated from the second. -/
theorem far {meet : Bool} (ha : a.check) (hb : b.check) (h : a.cross b meet)
    (hx : x ∈ a.body.flatMap Run.points ++ [a.last]) (hy : y ∈ b.points) :
    x.Far y := by
  have hx' : x ∈ a.rest.flatMap Run.points := by simpa [rest, single_points] using hx
  rw [← expand] at hy
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx'
  obtain ⟨s, hs, hy⟩ := List.mem_flatMap.mp hy
  have hav := Run.valid_of_check (Bool.and_eq_true_iff.mp ha).1 (List.mem_cons_of_mem _ hr)
  have hbv := Run.valid_of_check (Bool.and_eq_true_iff.mp hb).1 hs
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr
  exact Run.far_of_apart (List.all_eq_true.mp hc s hs)
    (Run.contains_of_mem hav hx) (Run.contains_of_mem hbv hy)

/-- Runs through the listed bends, starting at offset `n` on the first segment
then one on the others, stopping one step short of `q`. -/
def between (p : ℤ × ℤ) (n : ℕ) (q : ℤ × ℤ) : List (ℤ × ℤ) → List Run
  | [] => [⟨Run.advance p q n, Run.advance q p 1, 1⟩]
  | t :: ts => ⟨Run.advance p t n, t, 1⟩ :: between t 1 q ts

/-- Join the endpoints through the given bends. Count each bend once and
start at distance three for a heavy wheel point, one otherwise. The checks
on the resulting runs are separate. -/
def via (x : Diamond) (bends : List (ℤ × ℤ)) (y : Diamond) : Route :=
  ⟨x, between x.pos (if x.rad = 5 then 3 else 1) y.pos bends, y⟩

end Route

/-- Tile shapes up to a quarter turn or a multiple thereof. -/
inductive Shape where
  /-- North. -/
  | n
  /-- West and north. -/
  | wn
  /-- West and east. -/
  | we
  /-- West, north and east. -/
  | wne
  deriving DecidableEq

namespace Shape

/-- Number of occupied sides. -/
def arity : Shape → ℕ
  | n => 1
  | wn | we => 2
  | wne => 3

/-- Each of the four tile shapes has at least one arm. -/
instance instNeZeroArity (m : Shape) : NeZero m.arity :=
  ⟨by cases m <;> decide⟩

/-- Occupied sides are numbered clockwise starting with west when present. -/
abbrev Arm (m : Shape) := Fin m.arity

/-- Five slots per occupied side. -/
abbrev Slot (m : Shape) := m.Arm × Fin 5

/-- Center of the bundle on the internal horizontal rail at height 60. -/
def center (m : Shape) (i : m.Arm) : ℤ := match m with
  | n => 0
  | wn | wne => 90 * (i.val : ℤ) - 90
  | we => 180 * (i.val : ℤ) - 90

/-- Boundary point on arm i at lane j, numbered clockwise from 0 to 9.
The same formula extends the tracks outside that range. -/
def port (m : Shape) (i : m.Arm) (j : ℕ) : Diamond :=
  let d := 6 * (j : ℤ) - 27
  ⟨if m.center i < 0 then (-450, -d) else if 0 < m.center i then (450, d)
    else (d, -450), 1⟩

/-- Bends between the internal horizontal rail and a side, in order toward the side. -/
def turns (m : Shape) (i : m.Arm) (j : ℕ) : List (ℤ × ℤ) :=
  if m.center i = 0 then [] else [(m.center i + 6 * (j : ℤ) - 27, (m.port i j).pos.2)]

/-- The path entering at the odd lane of a slot and leaving at the even lane
of its successor under the constraint permutation. -/
def bridge (m : Shape) (x : m.Slot) : Route :=
  let z := gate (finRotate m.arity) x
  let i := 2 * x.2.val + 1
  let j := 2 * z.2.val
  let y : ℤ := 60 + 4 * ((10 * (x.1.val : ℤ) + i) - (10 * (z.1.val : ℤ) + j)).natAbs
  Route.via (m.port x.1 i) ((m.turns x.1 i).reverse ++
    [(m.center x.1 + 6 * (i : ℤ) - 27, y), (m.center z.1 + 6 * (j : ℤ) - 27, y)] ++
    m.turns z.1 j) (m.port z.1 j)

/-- In every shape, each constraint connection passes the route check. -/
theorem bridge_check (m : Shape) : ∀ x : m.Slot, (m.bridge x).check := by
  cases m <;> decide +kernel

/-- Different connections on a constraint tile are strictly separated,
including at both endpoints. -/
theorem bridge_cross (m : Shape) :
    ∀ x y : m.Slot, x ≠ y → (m.bridge x).cross (m.bridge y) false := by
  cases m <;> decide +kernel

end Shape

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
