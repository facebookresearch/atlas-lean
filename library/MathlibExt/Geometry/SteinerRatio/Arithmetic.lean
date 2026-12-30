/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Integer checks for local Steiner tree replacements

Each generator gives lengths in an integral coordinate system. A plan charges some
terminal links at 103/125, connects its tie sites to one junction at full price, and
reserves the larger of a terminal price and two ray prices for each barrier.
We evaluate the cost of explicit witnesses. No optimality of a junction or projection
is needed.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- Six lengths, with the last unused on a three-tip branch. -/
inductive Arm where
  | a | b | c | d | e | t
  deriving DecidableEq, Repr

/-- Labels for the endpoints of the local branch edges. -/
inductive Site where
  | O | A | B | C | D | E | H | G
  deriving DecidableEq, Repr

/-- The anchor, base and choice of sides for one barrier. -/
abbrev Gate := Site × Site × Bool

/-- The removed edges, deferred terminal pairs, points to join, and barriers for a move. -/
structure Plan where
  bill : List Arm
  pay : List (Site × Site)
  tie : List Site
  gates : List Gate

/-- Doubled coordinates with vertical scale √3. -/
def coords {R : Type} [Ring R] (l : Arm → R) : Site → R × R
  | .O => (0, 0)
  | .A => (-l .a, l .a)
  | .B => (-l .b, -l .b)
  | .C => (2 * l .c, 0)
  | .D => (2 * l .c + l .d, l .d)
  | .E => (2 * l .c + l .e, -l .e)
  | .H => (2 * l .c + l .d + 2 * l .e, l .d)
  | .G => (2 * l .c + l .d - l .t, l .d + l .t)

/-- Integer coordinates in the same basis. -/
abbrev XY := ℤ × ℤ

/-- Doubled directions for the two boundary rays on a given side. -/
def dirs (side : Bool) : XY × XY :=
  if side then ((2, 0), (1, 1)) else ((-1, -1), (-2, 0))

/-- Round √(x₁² + 3x₂²), twice the length in the frame, up to an integer. -/
def ceilingNorm (x : XY) : ℤ :=
  let n := (x.1 * x.1 + 3 * x.2 * x.2).toNat
  let s := n.sqrt
  if n ≤ s*s then s else ↑(s+1 : ℕ)

/-- A nonnegative parameter on the integer ray through d. -/
def foot (x d : XY) : ℤ := max 0 ((x.1 * d.1 + 3 * x.2 * d.2) / 4)

/-- A barrier price, with the terminal and both ray alternatives included. -/
def barrierBound (x : XY) (side : Bool) : ℤ :=
  let price := fun d : XY => 125 * ceilingNorm (x - foot x d • d)
  max (103 * ceilingNorm x) (max (price (dirs side).1) (price (dirs side).2))

/-- Oriented determinant in the integer coordinates. -/
def det (x y : XY) : ℤ := x.1 * y.2 - x.2 * y.1

/-- Twice the 60 degree rotation in the weighted coordinates. -/
def turn (x : XY) : XY := (x.1 - 3 * x.2, x.1 + x.2)

/-- A trial junction relative to zero, using integer division even in degenerate cases. -/
def candidate (x y : XY) : XY :=
  let q := x + x + turn (y - x)
  let z := turn x - (y + y)
  let n := det y z
  let d := det q z
  (n * q.1 / d, n * q.2 / d)

/-- A cheapest of three vertices and two trial junctions for the rounded cost. -/
def choose (x y : XY) : XY :=
  let f := fun j => ceilingNorm j + ceilingNorm (x - j) + ceilingNorm (y - j)
  let cheaper := fun i j => if f i ≤ f j then i else j
  cheaper (cheaper (cheaper 0 x) y) (cheaper (candidate x y) (candidate y x))

/-- A trial junction for a list of sites. Only its realized cost is used. -/
def junction (x : Site → XY) : List Site → XY
  | [i, j, k] => x k + choose (x i - x k) (x j - x k)
  | i :: _ => x i
  | [] => 0

/-- Integer excess over the plan's own budget, in units of 1/250. -/
def excess (l : Arm → ℤ) (p : Plan) : ℤ :=
  let x := coords l
  let j := junction x p.tie
  103 * (p.pay.map fun e => ceilingNorm (x e.1 - x e.2)).sum +
    125 * (p.tie.map fun i => ceilingNorm (x i - j)).sum +
    (p.gates.map fun g => barrierBound (x g.1 - x g.2.1) g.2.2).sum -
    250 * (p.bill.map l).sum

/-- A tuple listing the six lengths in order. -/
def arms {R : Type} (a b c d e t : R) : Arm → R
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .t => t

/-- A cone is specified by a list of integral generators. -/
abbrev Rays := List (Arm → ℤ)

/-- A binary subdivision with a mixture of weighted plans at each leaf. -/
inductive Cut where
  | leaf (weights : List (ℕ × ℕ))
  | split (i j : ℕ) (left right : Cut)

/-- Take the integer part of the midpoint in each coordinate. -/
def middle (r : Rays) (i j : ℕ) (k : Arm) : ℤ :=
  (r[i]?.getD 0 k + r[j]?.getD 0 k) / 2

/-- Check that both indices are present and the midpoint is exact. -/
def divisible (r : Rays) (i j : ℕ) : Bool :=
  decide (i < r.length ∧ j < r.length) &&
    [Arm.a, .b, .c, .d, .e, .t].all fun k =>
      decide (2 * middle r i j k = r[i]?.getD 0 k + r[j]?.getD 0 k)

/-- Check that the mixture is nonempty, each entry has a valid index in `ps` and a
positive weight, and the weighted sum of the plans' excesses is nonpositive on every
listed ray, using the same mixture throughout. -/
def checkLeaf (ps : List Plan) (r : Rays) (w : List (ℕ × ℕ)) : Bool :=
  !w.isEmpty && w.all (fun e => decide (e.1 < ps.length ∧ 0 < e.2)) &&
    r.all fun l => decide ((w.map fun e =>
      (e.2 : ℤ) * excess l (ps[e.1]?.getD ⟨[], [], [], []⟩)).sum ≤ 0)

/-- Check a tree starting at a specified cone. -/
def Cut.check (ps : List Plan) (r : Rays) : Cut → Bool
  | .leaf w => checkLeaf ps r w
  | .split i j a b =>
    divisible r i j && a.check ps (r.set i (middle r i j)) &&
      b.check ps (r.set j (middle r i j))

/-- A cone has a checked subdivision using plans from the given list. -/
def Certified (ps : List Plan) (r : Rays) : Prop := ∃ t : Cut, t.check ps r = true

/-- A checked subdivision of each half suffices when the splitting indices are present
and the midpoint is integral. -/
theorem Certified.join {ps : List Plan} {r : Rays} (i j : ℕ) (h : divisible r i j = true)
    (a : Certified ps (r.set i (middle r i j))) (b : Certified ps (r.set j (middle r i j))) :
    Certified ps r := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  exact ⟨.split i j a b, by simp [Cut.check, h, ha, hb]⟩

/-- A coordinate map in which the squared length of (x,y) is (x² + 3y²)/4. -/
structure Frame where
  vec : (ℝ × ℝ) →ₗ[ℝ] Plane
  metric : ∀ x : ℝ × ℝ, 4 * ‖vec x‖ ^ 2 = x.1 ^ 2 + 3 * x.2 ^ 2

/-- Interpret integer coordinates in the plane. -/
noncomputable def Frame.atInt (f : Frame) (x : XY) := f.vec (x.1, x.2)

/-- Local position relative to O. -/
noncomputable def Frame.pos (f : Frame) (l : Arm → ℝ) (i : Site) := f.vec (coords l i)

/-- A common junction and two ray parameters per gate, before enforcing signs. -/
abbrev Witness := Plane × (Gate → ℝ × ℝ)

/-- Both ray parameters at every gate are nonnegative. -/
def Feasible (u : Witness) : Prop := 0 ≤ u.2

/-- The maximum of the discounted price to the origin and full prices to the two
specified ray points, scaled by 250. -/
noncomputable def charge (x d e : Plane) (a b : ℝ) : ℝ :=
  max (206 * ‖x‖) (max (250 * ‖x - a • d‖) (250 * ‖x - b • e‖))

/-- Gate price at the indicated sites, scaled by 250. -/
noncomputable def Frame.toll (f : Frame) (x : Site → Plane) (u : Witness) (g : Gate) :=
  charge (x g.1 - x g.2.1) (f.atInt (dirs g.2.2).1) (f.atInt (dirs g.2.2).2)
    (u.2 g).1 (u.2 g).2

/-- Excess of the realized cost over the sum of the deleted lengths, scaled by 250. -/
noncomputable def Frame.gap (f : Frame) (p : Plan) (l : Arm → ℝ) (u : Witness) : ℝ :=
  let x := f.pos l
  (p.pay.map fun e => 206 * ‖x e.1 - x e.2‖).sum +
    (p.tie.map fun i => 250 * ‖x i - u.1‖).sum + (p.gates.map (f.toll x u)).sum -
    250 * (p.bill.map l).sum

/-- Include an integral length vector into the real length space. -/
def realRay (l : Arm → ℤ) : Arm → ℝ := fun i => l i

private theorem ceiling_sq (x : XY) :
    0 ≤ ceilingNorm x ∧ x.1 * x.1 + 3 * x.2 * x.2 ≤ ceilingNorm x * ceilingNorm x := by
  let n := (x.1 * x.1 + 3 * x.2 * x.2).toNat
  have h : x.1 * x.1 + 3 * x.2 * x.2 = (n : ℤ) :=
    (Int.toNat_of_nonneg (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])).symm
  unfold ceilingNorm
  dsimp only
  split
  · rename_i H
    rw [h]
    exact ⟨by positivity, by exact_mod_cast H⟩
  · rw [h]
    exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt n).le⟩

private theorem Frame.norm_le (f : Frame) (x : XY) : 2 * ‖f.atInt x‖ ≤ ceilingNorm x := by
  obtain ⟨ha, hb⟩ := ceiling_sq x
  have h : (x.1 : ℝ) * x.1 + 3 * x.2 * x.2 ≤ (ceilingNorm x : ℝ) * ceilingNorm x := by
    exact_mod_cast hb
  have hn : (0 : ℝ) ≤ ceilingNorm x := by exact_mod_cast ha
  unfold Frame.atInt
  have hm := f.metric (x.1, x.2)
  dsimp only at hm
  nlinarith

private theorem Frame.sub_int (f : Frame) (x y : XY) :
    f.atInt x - f.atInt y = f.atInt (x - y) := by
  simp [Frame.atInt, ← map_sub, Prod.mk_sub_mk]

private theorem Frame.ray_le (f : Frame) (x d : XY) (n : ℤ) :
    250 * ‖f.atInt x - (n : ℝ) • f.atInt d‖ ≤ 125 * (ceilingNorm (x - n • d) : ℝ) := by
  have h : (n : ℝ) • f.atInt d = f.atInt (n • d) := by
    simp [Frame.atInt, ← map_smul, Prod.smul_mk, zsmul_eq_mul]
  rw [h, f.sub_int]
  linarith only [f.norm_le (x - n • d)]

private theorem Frame.charge_le (f : Frame) (x : XY) (side : Bool) :
    charge (f.atInt x) (f.atInt (dirs side).1) (f.atInt (dirs side).2)
      (foot x (dirs side).1) (foot x (dirs side).2) ≤ barrierBound x side := by
  simp only [barrierBound, Int.cast_max, Int.cast_mul, Int.cast_ofNat, charge]
  exact max_le_max (by linarith only [f.norm_le x]) (max_le_max (f.ray_le ..) (f.ray_le ..))

private theorem Frame.pos_int (f : Frame) (l : Arm → ℤ) (i : Site) :
    f.pos (realRay l) i = f.atInt (coords l i) := by
  cases i <;> simp [Frame.pos, coords, realRay, Frame.atInt]

/-- Each integral evaluation supplies a feasible junction and ray parameters whose
real excess is bounded by the computed integer for the same plan and lengths. -/
theorem Frame.realize (f : Frame) (p : Plan) (l : Arm → ℤ) :
    ∃ u : Witness, Feasible u ∧ f.gap p (realRay l) u ≤ excess l p := by
  let x := coords l
  let par := fun (g : Gate) (d : XY) => (foot (x g.1 - x g.2.1) d : ℝ)
  let u : Witness := (f.atInt (junction x p.tie),
    fun g => (par g (dirs g.2.2).1, par g (dirs g.2.2).2))
  refine ⟨u, fun g => ?_, ?_⟩
  · exact ⟨Int.cast_nonneg (le_max_left _ _), Int.cast_nonneg (le_max_left _ _)⟩
  simp only [Frame.gap, excess, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_list_sum, List.map_map, Function.comp_def]
  refine sub_le_sub (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun e _ => ?_
    rw [f.pos_int, f.pos_int, f.sub_int]
    linarith only [f.norm_le (coords l e.1 - coords l e.2)]
  · rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun i _ => ?_
    dsimp only [u, x]
    rw [f.pos_int, f.sub_int]
    linarith only [f.norm_le (coords l i - junction (coords l) p.tie)]
  · refine List.sum_le_sum fun g _ => ?_
    rw [Frame.toll, f.pos_int, f.pos_int, f.sub_int]
    exact f.charge_le _ _

end MathlibExt.Geometry.SteinerRatio
