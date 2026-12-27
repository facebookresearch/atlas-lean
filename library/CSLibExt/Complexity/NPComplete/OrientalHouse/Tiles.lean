/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Blocks

/-!
# Rectilinear drawings for the incidence tiles

The three possible arm directions in a tile, before rotation, are west,
north and east. Each carries five tracks. Straight runs are represented by
their two ends. To rule out unintended intersections we compare their
coordinate intervals, including their endpoints, rather than expanding
them into individual blocks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

/-- Bounds of a closed rectangle, allowing a line segment or a single block. -/
structure Box where
  lo : Point
  hi : Point

/-- A block of the closed rectangle. -/
def Box.Has (b : Box) (p : Point) : Prop :=
  b.lo.1 ≤ p.1 ∧ p.1 ≤ b.hi.1 ∧ b.lo.2 ≤ p.2 ∧ p.2 ≤ b.hi.2

/-- Interval test for two rectangles to have no common block. -/
def Box.apart (a b : Box) : Bool :=
  a.hi.1 < b.lo.1 || b.hi.1 < a.lo.1 || a.hi.2 < b.lo.2 || b.hi.2 < a.lo.2

theorem Box.excludes {a b : Box} {p : Point} (h : a.apart b) (ha : a.Has p) (hb : b.Has p) :
    False := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold Has at ha hb
  omega

/-- A straight run with its two ends. -/
structure Run where
  a : Point
  b : Point

namespace Run

/-- The closed bounding box. -/
def box (r : Run) : Box :=
  ⟨(min r.a.1 r.b.1, min r.a.2 r.b.2), (max r.a.1 r.b.1, max r.a.2 r.b.2)⟩

/-- A nonconstant horizontal or vertical segment. -/
def axial (r : Run) : Bool :=
  (r.a.1 == r.b.1 && r.a.2 != r.b.2) || (r.a.2 == r.b.2 && r.a.1 != r.b.1)

/-- The run ends at the given junction. -/
def End (r : Run) (p : Point) := p = r.a ∨ p = r.b

/-- Two runs are disjoint, or their overlap is just one common endpoint. -/
def compatible (r s : Run) : Bool :=
  r.box.apart s.box ||
    ((r.a == s.a || r.a == s.b || r.b == s.a || r.b == s.b) &&
      max r.box.lo.1 s.box.lo.1 == min r.box.hi.1 s.box.hi.1 &&
      max r.box.lo.2 s.box.lo.2 == min r.box.hi.2 s.box.hi.2)

theorem end_mem {r : Run} {p : Point} (h : r.End p) : r.box.Has p := by
  rcases h with rfl | rfl <;> simp [Box.Has, box]

theorem meeting {r s : Run} {p : Point} (h : compatible r s)
    (hr : r.box.Has p) (hs : s.box.Has p) : r.End p ∧ s.End p := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with sep | ⟨⟨common, hx⟩, hy⟩
  · exact (Box.excludes sep hr hs).elim
  have he : ∃ q, r.End q ∧ s.End q := by
    unfold End
    rcases common with ((e | e) | e) | e
    · exact ⟨_, .inl rfl, .inl e⟩
    · exact ⟨_, .inl rfl, .inr e⟩
    · exact ⟨_, .inr rfl, .inl e⟩
    · exact ⟨_, .inr rfl, .inr e⟩
  obtain ⟨q, hq, ht⟩ := he
  have h₁ := end_mem hq
  have h₂ := end_mem ht
  unfold Box.Has at hr hs h₁ h₂
  have eq : p = q := by apply Prod.ext <;> omega
  exact eq ▸ And.intro hq ht

/-- A partition test on a list of runs. -/
def simple : List Run → Bool
  | [] => true
  | r :: rs => r.axial && rs.all (compatible r) && simple rs

theorem simple_spec {rs : List Run} (h : simple rs) :
    (∀ r ∈ rs, r.axial = true) ∧ rs.Pairwise (fun r s =>
      ∀ p, r.box.Has p → s.box.Has p → r.End p ∧ s.End p) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [simple, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    obtain ⟨h₁, h₂⟩ := ih hc
    rw [List.forall_mem_cons, List.pairwise_cons]
    exact ⟨⟨ha, h₁⟩, fun s hs _ => meeting (hb s hs), h₂⟩

end Run

/-- The four nonempty sets of at most three boundary sides, up to rotation. -/
inductive Shape
  | north | corner | straight | three
  deriving DecidableEq

/-- Centers of the vertical lanes in order from west to east. -/
def centers : Shape → List ℤ
  | .north => [0]
  | .corner => [-90, 0]
  | .straight => [-90, 90]
  | .three => [-90, 0, 90]

/-- Track offsets at the boundary, in clockwise order. -/
def offsets : List ℤ := [-20, -8, 0, 8, 20]

/-- Connect consecutive vertices of a polygonal line. -/
def runs : List Point → List Run
  | a :: b :: ps => ⟨a, b⟩ :: runs (b :: ps)
  | _ => []

/-- Boundary block of a track with center `c` and offset `t`. -/
def terminal (c t : ℤ) : Point :=
  if c < 0 then (-260, -t) else if c > 0 then (260, t) else (t, -260)

/-- Runs from the boundary to row 35. -/
def fan (m : Shape) : List Run :=
  (centers m).flatMap fun c => offsets.flatMap fun t =>
    let a := terminal c t
    let b : Point := (c + t, 35)
    if c = 0 then runs [a, b] else runs [a, (c + t, a.2), b]

/-- A horizontal bar with one vertical tooth per indicated lane. -/
def comb (xs : List ℤ) (y : ℤ) : List Run :=
  (xs.map fun x => Run.mk (x, 35) (x, y)) ++ runs (xs.map fun x => (x, y))

/-- Consecutive arms share a four-track sector. -/
def sectors : List ℤ → List Run
  | c :: d :: more => comb [c + 8, c + 20, d - 20, d - 8] 51 ++ sectors (d :: more)
  | _ => []

/-- The outer sector wraps below the bar joining the centers. -/
def outside (l r : ℤ) : List Run :=
  comb [l - 20, l - 8] 45 ++ comb [r + 8, r + 20] 45 ++
    runs [(l - 20, 45), (l - 20, 99), (r + 20, 99), (r + 20, 45)]

/-- Full constraint drawing, separating the two outer sectors for arity one. -/
def gate (m : Shape) : List Run :=
  let cs := centers m
  fan m ++ if m = .north then comb [-20, -8] 40 ++ comb [0] 45 ++ comb [8, 20] 40
  else comb cs 75 ++ sectors cs ++ outside (cs.headD 0) (cs.getLastD 0)

/-- All intersections in the constraint drawings are at the indicated junctions. -/
theorem gate_simple (m : Shape) : Run.simple (gate m) := by
  cases m <;> decide +kernel

/-- The center column of the main switch. -/
def middle (m : Shape) : ℤ := if m = .corner then -45 else 0

/-- Main switch and auxiliary core rectangles. -/
def cores (m : Shape) : List Box :=
  let cs := centers m
  let w : ℤ := 2 * cs.length
  let aux (x : ℤ) : Box := ⟨(x - 7, 69), (x + 9, 102)⟩
  ⟨(middle m - 5 * w - 2, 181), (middle m + 5 * w + 4, 212 + 2 * w)⟩ ::
    (cs.zip (cs.drop 1 ++ [cs.getLastD 0 + 86])).flatMap fun z =>
      [aux (z.1 + 25), aux (z.2 - 27)]

/-- From the upper edge of the main core to row 131. Lanes moving left
turn in increasing order, then lanes moving right in decreasing order. -/
def feed (m : Shape) : List Run :=
  let cs := centers m
  let w : ℤ := 2 * cs.length
  let targets := cs.flatMap fun c => [c - 8, c, c + 8, c + 42]
  targets.zipIdx.flatMap fun z =>
    let j : ℤ := z.2
    let x := middle m + if j < w then -5 * (w - j) else 7 + 5 * (j - w)
    let y := if z.1 < x then 179 - 2 * j else 133 + 2 * j
    if x = z.1 then runs [(x, 180), (x, 131)]
    else runs [(x, 180), (x, y), (z.1, y), (z.1, 131)]

/-- The inner three lanes go directly to the arm. The fourth joins the
inner outlets of the gap switches. The two outer outlets go to the two
neighboring arms, wrapping below the main core at the last gap. -/
def gap (first c : ℤ) (next : Option ℤ) : List Run :=
  let e := (next.getD (c + 86)) - 27
  ([-8, 0, 8] : List ℤ).map (fun k => Run.mk (c + k, 131) (c + k, 35)) ++
    runs [(c + 20, 68), (c + 20, 35)] ++
    runs [(c + 32, 68), (c + 32, 50), (c + 42, 50), (e - 5, 50), (e - 5, 68)] ++
    runs [(c + 42, 131), (c + 42, 50)] ++
    if next.isSome then runs [(e + 7, 68), (e + 7, 35)]
    else runs [(e + 7, 68), (e + 7, 42), (c + 82, 42), (c + 82, 240),
      (first - 45, 240), (first - 45, 42), (first - 20, 42), (first - 20, 35)]

/-- Full exterior of a signal tile. Runs stop one block outside each core. -/
def signal (m : Shape) : List Run :=
  let cs := centers m
  fan m ++ feed m ++ cs.zipIdx.flatMap fun z => gap (cs.headD 0) z.1 cs[z.2 + 1]?

/-- All signal segments are disjoint except at common endpoints. -/
theorem signal_simple (m : Shape) : Run.simple (signal m) := by
  cases m <;> decide +kernel

/-- Distinct entries stand for disjoint rectangles. -/
def disjoint : List Box → Bool
  | [] => true
  | b :: bs => bs.all (b.apart ·) && disjoint bs

/-- Bounds and separation for the switch rectangles and runs. -/
def fits (m : Shape) : Bool :=
  let inside (b : Box) := decide (-260 ≤ b.lo.1 ∧ b.hi.1 ≤ 260 ∧ -260 ≤ b.lo.2 ∧ b.hi.2 ≤ 260)
  let boxes := cores m
  boxes.all inside && disjoint boxes &&
    (gate m).all (fun r => inside r.box) &&
    (signal m).all (fun r => inside r.box && boxes.all (r.box.apart ·))

/-- The unrotated templates fit the tile and the exterior runs avoid the cores. -/
theorem fits_all (m : Shape) : fits m := by
  cases m <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
