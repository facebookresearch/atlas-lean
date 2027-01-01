/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Bounds

/-!
# Tests on integer data for paired components

Each row is either a terminal component or a list of possible splits. Each split points
to one row. Except at the root, it occurs once on the left and once on the right of
the mirror split. The cost and entropy bounds use directed exponential estimates;
multiplicities, histograms and mirror relations are checked directly.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

/-- A weight triple gives one natural number for each of the three faces. -/
structure Weights where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Inhabited

/-- The visible label is the z weight for `true` and the y weight for `false`. -/
def Weights.label (v : Weights) (h : Bool) := if h then v.z else v.y

/-- The z test is forced when z is positive and exactly one of x and y vanishes; the y test is
forced when z vanishes and x and y are positive. -/
def Weights.forced (v : Weights) (h : Bool) : Bool :=
  if h then v.z != 0 && ((v.x == 0 && v.y != 0) || (v.y == 0 && v.x != 0))
  else v.z == 0 && v.x != 0 && v.y != 0

/-- Subtract the child weights from the parent weights using natural subtraction. -/
def Weights.complement (p v : Weights) : Weights := ⟨p.x - v.x, p.y - v.y, p.z - v.z⟩

/-- The total weight is the sum of the three face weights. -/
def Weights.total (v : Weights) := v.x + v.y + v.z

/-- A weight triple is terminal when at least one face has weight zero. -/
def Weights.terminal (v : Weights) : Bool := v.x == 0 || v.y == 0 || v.z == 0

/-- Take the first nonzero weight in x, y, z order, or zero if all vanish. -/
def Weights.firstWeight (v : Weights) := if v.x ≠ 0 then v.x else if v.y ≠ 0 then v.y else v.z

/-- This table lists class sizes by level and weight, defaulting to `[1]`. -/
def masses (k j : ℕ) : List ℕ :=
  match k, j with
  | 0, 1 => [5]
  | 1, 1 | 1, 3 => [10]
  | 1, 2 => [2, 25]
  | 2, 1 | 2, 7 => [20]
  | 2, 2 | 2, 6 => [4, 50, 100]
  | 2, 3 | 2, 5 => [20, 40, 500]
  | 2, 4 => [2, 200, 4, 100, 625]
  | _, _ => [1]

/-- The number of classes is the length of the mass list. -/
def classes (k j : ℕ) := (masses k j).length

-- A split contributes to its parent's tag counts once for each child. With exactly
-- one nonsingleton tag alphabet, both units are credited to that child. If both
-- children have two tags, give one unit to each diagonal class (the test is affine).
/-- At a fixed child level, a child tag and the two child weights determine a parent tag index
and its multiplicity. -/
def contribution (k j r i : ℕ) : ℕ × ℕ :=
  if k == 0 then (if j == 1 && r == 1 then 1 else 0, 1)
  else if j == 2 then
    if r == 2 then (2 + 2 * i, 1)
    else if r == 1 || r == 3 then (1 + i, 2) else (i, 2)
  else if r == 2 then (0, 0)
  else if j == 1 && r == 1 || j == 3 && r == 3 then (2, 1)
  else if j == 1 && r == 3 || j == 3 && r == 1 then (1, 1)
  else (0, 1)

/-- A profile records a level, face weights, a count and two tag histograms. -/
structure Profile where
  level : ℕ
  weight : Weights
  count : ℕ
  y : List ℕ
  z : List ℕ
  deriving Inhabited, DecidableEq

/-- Select the z histogram for `true` and the y histogram for `false`. -/
def Profile.hist (p : Profile) (h : Bool) := if h then p.z else p.y

/-- Level three marks the root. -/
def Profile.root (p : Profile) : Bool := p.level == 3

/-- A profile is terminal if it is not the root and has a zero-weight face. -/
def Profile.terminal (p : Profile) : Bool := !p.root && p.weight.terminal

/-- Subtract one from the level, stopping at zero. -/
def Profile.childLevel (p : Profile) := p.level - 1

private def Profile.right (p : Profile) (e : Weights) := if p.root then e else p.weight.complement e

/-- The root has one branch and other profiles have two. -/
def Profile.fan (p : Profile) : ℕ := if p.root then 1 else 2

/-- A conditional test stores a base cost and a list of integer tag prices. -/
structure Test where
  base : ℕ
  price : List ℤ
  deriving Inhabited

/-- A card records a child profile, multiplicity, entropy, mirror index and two tests. -/
structure Card where
  child : Profile
  count : ℕ
  entropy : ℕ
  mirror : ℕ
  y : Test
  z : Test
  deriving Inhabited

/-- A card inherits its child's weight triple. -/
def Card.weight (e : Card) := e.child.weight

/-- Select the z test for `true` and the y test for `false`. -/
def Card.test (e : Card) (h : Bool) := if h then e.z else e.y

/-- Read the indicated tag price, using zero for a missing entry. -/
def Card.raw (e : Card) (h : Bool) (i : ℕ) := (e.test h).price[i]?.getD 0

/-- A row combines a source profile with cards, x costs and terminal counts and bounds. -/
structure Row where
  source : Profile
  cards : List Card
  xCost : List ℤ × List ℤ × List ℤ
  leafCounts : List ℕ
  leafBounds : List ℕ
  deriving Inhabited

/-- These are the zero-based indices of a list. -/
def ids {α : Type} (xs : List α) := List.range xs.length

/-- Look up a card's mirror in the row, returning the default card if absent. -/
def Row.partner (r : Row) (e : Card) := r.cards[e.mirror]?.getD default

/-- Add the three indexed x costs, counting missing entries as zero. -/
def Row.first (r : Row) (w : Weights) : ℤ :=
  r.xCost.1[w.x]?.getD 0 + r.xCost.2.1[w.y]?.getD 0 + r.xCost.2.2[w.z]?.getD 0

/-- Add the base and first tag price, plus the mirror price away from the root. -/
def Row.cost (r : Row) (h : Bool) (e : Card) (i j : ℕ) : ℤ :=
  (e.test h).base + e.raw h i + (if r.source.root then 0 else (r.partner e).raw h j)

/-- Use the upper discount estimate for nonnegative costs and `digits + 1` otherwise. -/
def upperCost (z : ℤ) : ℕ := if z < 0 then digits + 1 else above z.toNat rounds

/-- Sum the `upperCost` values for cards with the specified x weight. -/
def Row.xNorm (r : Row) (j : ℕ) :=
  (r.cards.map fun e => if e.weight.x == j then upperCost (r.first e.weight) else 0).sum

/-- Sum the `upperCost` values for a visible label and two observed tags. -/
def Row.testNorm (r : Row) (h : Bool) (a i j : ℕ) :=
  (r.cards.map fun e =>
    if e.weight.label h == a then upperCost (r.cost h e i j) else 0).sum

/-- The second observation ranges over complementary classes, or only zero at the root. -/
def Row.obs (r : Row) (h : Bool) (a : ℕ) :=
  List.range (if r.source.root then 1 else
    classes r.source.childLevel (r.source.weight.label h - a))

/-- Check the conditional sum bound for every pair of observations at one visible label. -/
def Row.checkSide (r : Row) (h : Bool) (a : ℕ) : Bool :=
  (List.range (classes r.source.childLevel a)).all fun i =>
    (r.obs h a).all fun j => decide (r.testNorm h a i j ≤ digits)

/-- Test the x, y and z normalisations for labels from zero through `2^level`. -/
def Row.checkNorm (r : Row) : Bool :=
  (List.range (2 ^ r.source.level + 1)).all fun i =>
    decide (r.xNorm i ≤ digits) && r.checkSide false i && r.checkSide true i

/-- Sum the contributions of the child histograms to one parent tag. -/
def Row.histMass (r : Row) (h : Bool) (k : ℕ) : ℕ :=
  (r.cards.map fun e =>
    let j := e.weight.label h
    let u := r.source.weight.label h - j
    let a := e.child.hist h
    ((ids a).map fun i =>
      let t := contribution r.source.childLevel j u i
      if t.1 == k then a[i]?.getD 0 * t.2 else 0).sum).sum

/-- Skip the root and otherwise check the histogram's size, mass and terminal or split rule. -/
def Row.checkHist (r : Row) (h : Bool) : Bool :=
  let a := r.source.hist h
  let j := r.source.weight.label h
  if r.source.root then true
  else a.length == classes r.source.level j && a.sum == r.source.count &&
    if r.source.terminal then a == (if j == 0 then [r.source.count] else r.leafCounts)
    else (ids a).all fun i => r.histMass h i == 2 * a[i]?.getD 0

/-- Check price list length, the root midpoint rule and agreement among unforced cards of like
label. -/
def Row.uniform (r : Row) (h : Bool) (e : Card) : Bool :=
  let a := e.weight.label h
  let v := (e.test h).price
  v.length == classes r.source.childLevel a &&
    (!(r.source.root && a == 4) || 2 * e.raw h 3 == e.raw h 2 + e.raw h 4) &&
    (e.weight.forced h || r.cards.all fun f =>
      f.weight.forced h || f.weight.label h != a || (f.test h).price == v)

/-- Check multiplicity, child level and weights, entropy, mirror conditions and both price lists. -/
def Row.checkCard (r : Row) (e : Card) : Bool :=
  let u := r.source
  let v := e.child
  let m := r.partner e
  decide (0 < e.count) && v.level == u.childLevel && v.count == u.fan * e.count &&
    v.weight.total == 2 ^ u.level &&
    decide (u.count * below e.entropy rounds ≥ digits * e.count) &&
    (u.root || (decide (e.mirror < r.cards.length) &&
      m.weight == u.weight.complement v.weight && m.count == e.count &&
      v.weight.x + m.weight.x == u.weight.x && v.weight.y + m.weight.y == u.weight.y &&
      v.weight.z + m.weight.z == u.weight.z)) && r.uniform false e && r.uniform true e

/-- A permitted triple totals `2^level` and, off the root, fits the parent componentwise. -/
def Profile.allowed (p : Profile) (w : Weights) : Bool :=
  w.total == 2 ^ p.level && (p.root ||
    (decide (w.x ≤ p.weight.x) && decide (w.y ≤ p.weight.y) && decide (w.z ≤ p.weight.z)))

/-- Check that every permitted weight triple occurs among the cards. -/
def Row.complete (r : Row) : Bool :=
  let d := 2 ^ r.source.level
  (List.range (d + 1)).all fun x => (List.range (d + 1)).all fun y =>
    let w : Weights := ⟨x, y, d - (x + y)⟩
    !r.source.allowed w || r.cards.any fun e => decide (e.weight = w)

/-- Check that a leaf has no cards and its counts and bounds pass the class tests. -/
def Row.checkLeaf (r : Row) : Bool :=
  let p := r.source
  let m := masses p.level p.weight.firstWeight
  r.cards.isEmpty && r.leafCounts.sum == p.count && r.leafCounts.length == m.length &&
    r.leafBounds.length == m.length && (ids m).all fun i =>
      let w := r.leafCounts[i]?.getD 0
      decide (0 < w) && decide (digits * w ≤
        p.count * m[i]?.getD 0 * below (r.leafBounds[i]?.getD 0) rounds)

/-- Check the source and histograms, then the leaf data or the full list of splits. -/
def Row.checkShape (r : Row) : Bool :=
  let p := r.source
  decide (0 < p.count) && decide (p.level ≤ 3) &&
    (p.root || p.weight.total == 2 ^ (p.level + 1)) && r.checkHist false && r.checkHist true &&
    if p.terminal then r.checkLeaf else
      decide (0 < p.level) && r.leafCounts.isEmpty && r.leafBounds.isEmpty &&
        (r.cards.map Card.count).sum == p.count && decide (r.cards.map Card.weight).Nodup &&
        r.complete && r.cards.all r.checkCard

/-- Sum the card entropies weighted by multiplicity. -/
def Row.entropy (r : Row) : ℕ := (r.cards.map fun e => e.count * e.entropy).sum

/-- Sum the leaf bounds weighted by their corresponding counts, treating missing bounds as zero. -/
def Row.volume (r : Row) : ℕ :=
  ((ids r.leafCounts).map fun i => r.leafCounts[i]?.getD 0 * r.leafBounds[i]?.getD 0).sum

/-- Sum the first costs weighted by card multiplicity. -/
def Row.totalX (r : Row) : ℤ := (r.cards.map fun e => (e.count : ℤ) * r.first e.weight).sum

/-- Add the base costs weighted by multiplicity and tag prices weighted by child histograms. -/
def Row.totalSide (r : Row) (h : Bool) : ℤ :=
  (r.cards.map fun e =>
    let a := e.child.hist h
    ((e.count * (e.test h).base : ℕ) : ℤ) +
      ((ids a).map fun i => ((a[i]?.getD 0 : ℕ) : ℤ) * e.raw h i).sum).sum

end Cslib.Complexity.Algebraic.CyclicProducts.Internal
