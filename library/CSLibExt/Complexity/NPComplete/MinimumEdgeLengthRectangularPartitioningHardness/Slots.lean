/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Panels

/-!
# Finite panel calculations

To analyze a fixed panel, start with the boundary choices of a single site. In a
concatenation enumerate matching boundary words and keep the exterior words. The
resulting list represents precisely all possible assignments, not just a sample.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid

private def options : Option Bool → List Profile
  | none => [⟨0, 0, 0, 0⟩]
  | some false => [⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  | some true => [⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩]

private theorem options_iff (a : Option Bool) (l u r d : Bool) :
    (⟨l.toNat, u.toNat, r.toNat, d.toNat⟩ : Profile) ∈ options a ↔ fits a l u r d := by
  have check : ∀ b c e f : Bool,
      (⟨b.toNat, c.toNat, e.toNat, f.toNat⟩ : Profile) ∈ options a ↔ fits a b c e f := by
    rcases a with _ | (_ | _) <;> simp only [fits] <;> decide +kernel
  exact check l u r d

private theorem unit_iff (a : Option Bool) (p : Profile) : p ∈ options a ↔
    (⟨1, 1, fun _ _ => a⟩ : Panel).Admits p := by
  have single (f : ℕ → Bool) : word 1 f = (f 0).toNat := by
    simp [word, Cslib.Complexity.BitstringSpan.bitsVal]
  constructor
  · intro hp
    have small : ∀ q ∈ options a, ∃ l u r d : Bool, q = ⟨l.toNat, u.toNat, r.toNat, d.toNat⟩ := by
      rcases a with _ | (_ | _) <;> decide +kernel
    obtain ⟨l, u, r, d, rfl⟩ := small p hp
    refine ⟨fun x _ => if x = 0 then l else r, fun _ y => if y = 0 then u else d, ?_, ?_⟩
    · intro x hx y hy
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
      exact (options_iff _ _ _ _ _).mp hp
    · simp [Panel.trace, single]
  · rintro ⟨H, V, hv, rfl⟩
    simp only [Panel.trace, single, options_iff]
    exact hv 0 Nat.zero_lt_one 0 Nat.zero_lt_one

private def matchAll (test : Profile → Profile → Bool) (combine : Profile → Profile → Profile)
    (l r : List Profile) : List Profile :=
  l.flatMap fun a => r.filterMap fun b => if test a b then some (combine a b) else none

private theorem mem_matchAll {test : Profile → Profile → Bool}
    {combine : Profile → Profile → Profile}
    {l r : List Profile} {p : Profile} : p ∈ matchAll test combine l r ↔
      ∃ a b, a ∈ l ∧ b ∈ r ∧ test a b ∧ combine a b = p := by
  simp only [matchAll, List.mem_flatMap, List.mem_filterMap]
  grind

/-- An array of sites with its complete, possibly redundant list of boundary profiles. -/
private structure ArraySpec (w h : ℕ) where
  site : ℕ → ℕ → Option Bool
  table : List Profile
  spec : ∀ p, p ∈ table ↔ (⟨w, h, site⟩ : Panel).Admits p

private def atom (a : Option Bool) : ArraySpec 1 1 := ⟨_, options a, unit_iff a⟩

variable {w h i j : ℕ}

private def ArraySpec.panel (a : ArraySpec w h) : Panel := ⟨w, h, a.site⟩

private def ArraySpec.right (a : ArraySpec w h) (b : ArraySpec i h) : ArraySpec (w + i) h where
  site := (a.panel.right b.panel).site
  table := matchAll (fun x y => x.r == y.l) (Profile.right w) a.table b.table
  spec p := by
    rw [mem_matchAll]
    simp only [a.spec, b.spec, beq_iff_eq]
    exact (Panel.admits_right (A := a.panel) (B := b.panel) rfl).symm

private def ArraySpec.below (a : ArraySpec w h) (b : ArraySpec w j) : ArraySpec w (h + j) where
  site := (a.panel.below b.panel).site
  table := matchAll (fun x y => x.d == y.u) (Profile.below h) a.table b.table
  spec p := by
    rw [mem_matchAll]
    simp only [a.spec, b.spec, beq_iff_eq]
    exact (Panel.admits_below (A := a.panel) (B := b.panel) rfl).symm

-- A block is assembled from six-by-six units, so all offsets in a composition are even.
private structure Block (w h : ℕ) extends ArraySpec w h where
  evenW : w % 2 = 0
  evenH : h % 2 = 0
  stagger : toArraySpec.panel.Staggered

private def Block.right (a : Block w h) (b : Block i h) : Block (w + i) h where
  toArraySpec := a.toArraySpec.right b.toArraySpec
  evenW := by rw [Nat.add_mod, a.evenW, b.evenW]
  evenH := a.evenH
  stagger := a.stagger.right b.stagger rfl a.evenW

private def Block.below (a : Block w h) (b : Block w j) : Block w (h + j) where
  toArraySpec := a.toArraySpec.below b.toArraySpec
  evenW := a.evenW
  evenH := by rw [Nat.add_mod, a.evenH, b.evenH]
  stagger := a.stagger.below b.stagger rfl a.evenH

private def Block.cache (a : Block w h) (ps : List Profile) (e : a.table = ps) : Block w h where
  site := a.site
  table := ps
  spec p := e ▸ a.spec p
  evenW := a.evenW
  evenH := a.evenH
  stagger := a.stagger

-- A half-unit is three columns wide. A triple lists its cells from left to right.
private abbrev Triple := Option Bool × Option Bool × Option Bool

private def triple (t : Triple) := ((atom t.1).right (atom t.2.1)).right (atom t.2.2)

private def half (a b c d e f : Triple) : ArraySpec 3 6 :=
  (((((triple a).below (triple b)).below (triple c)).below (triple d)).below
    (triple e)).below (triple f)

private abbrev O : Option Bool := none
private abbrev R : Option Bool := some false
private abbrev X : Option Bool := some true
private abbrev blank : Triple := (O, O, O)
private abbrev one : Triple := (R, O, O)
private abbrev adapter : Triple := (X, O, O)

private def unitBlock (a b : ArraySpec 3 6)
    (ok : ∀ x ∈ List.range 6, ∀ y ∈ List.range 6,
      (((a.right b).site x y).isSome → x % 2 = 1 ∨ y % 2 = 1) ∧
      ((a.right b).site x y = some true → x % 2 = 1 ∧ y % 2 = 1)) : Block 6 6 where
  toArraySpec := a.right b
  evenW := rfl
  evenH := rfl
  stagger := fun _ hx _ hy => ok _ (List.mem_range.mpr hx) _ (List.mem_range.mpr hy)

-- West, north, east, south contacts use the middle position of their side, hence bit 3.
private def across : Block 6 6 :=
  (unitBlock (half blank blank blank (R, R, R) blank blank)
    (half blank blank blank (R, R, R) blank blank) (by decide +kernel)).cache
    [⟨8, 0, 8, 0⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def empty : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half blank blank blank blank blank blank) (by decide +kernel)).cache
    [⟨0, 0, 0, 0⟩] (by decide +kernel)

private def pin : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half blank blank blank (R, R, R) blank blank) (by decide +kernel)).cache
    [⟨0, 0, 8, 0⟩] (by decide +kernel)

private def topLeft : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half blank blank blank (R, R, R) one adapter) (by decide +kernel)).cache
    [⟨0, 0, 8, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def merge : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half one adapter one (R, R, X) one one) (by decide +kernel)).cache
    [⟨0, 8, 8, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 8, 8⟩] (by decide +kernel)

private def bottomRight : Block 6 6 :=
  (unitBlock (half blank blank blank (R, X, R) blank blank)
    (half one one one one blank blank) (by decide +kernel)).cache
    [⟨8, 8, 0, 0⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def topRight : Block 6 6 :=
  (unitBlock (half blank blank blank (R, X, R) blank blank)
    (half blank blank blank one one adapter) (by decide +kernel)).cache
    [⟨8, 0, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def bottomLeft : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half one one one (R, R, R) blank blank) (by decide +kernel)).cache
    [⟨0, 8, 8, 0⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def vertical : Block 6 6 :=
  (unitBlock (half blank blank blank blank blank blank)
    (half one one one one one one) (by decide +kernel)).cache
    [⟨0, 8, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def takeDown : Block 6 6 :=
  (unitBlock (half blank blank blank (R, R, R) blank blank)
    (half blank blank blank (R, R, R) one one) (by decide +kernel)).cache
    [⟨8, 0, 8, 0⟩, ⟨8, 0, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def takeUp : Block 6 6 :=
  (unitBlock (half blank blank blank (R, R, R) blank blank)
    (half one adapter one (R, R, R) blank blank) (by decide +kernel)).cache
    [⟨8, 8, 0, 0⟩, ⟨8, 0, 8, 0⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def fork : Block 6 6 :=
  (unitBlock (half blank blank blank (R, R, R) blank blank)
    (half one adapter one one one one) (by decide +kernel)).cache
    [⟨8, 8, 0, 0⟩, ⟨8, 0, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def positive : Block 6 6 :=
  (unitBlock (half blank blank blank (R, X, R) blank blank)
    (half one adapter one (X, R, R) one one) (by decide +kernel)).cache
    [⟨8, 0, 8, 0⟩, ⟨0, 8, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def negative : Block 6 6 :=
  (unitBlock (half blank blank blank (R, X, R) blank blank)
    (half one one one (X, R, R) one adapter) (by decide +kernel)).cache
    [⟨8, 8, 8, 8⟩, ⟨0, 8, 0, 8⟩, ⟨0, 0, 0, 0⟩] (by decide +kernel)

private def strip (a b c d e f g i j k : Block 6 6) : Block 60 6 :=
  let left := (((a.right b).right c).right d).right e
  let right := (((f.right g).right i).right j).right k
  left.right right

private def stack (a b c d : Block w 6) : Block w 24 := ((a.below b).below c).below d

private def stack4 (a b c d : Block w 24) : Block w 96 := ((a.below b).below c).below d

-- Each rail forks and recombines around each of the two vertical strands. The detours
-- have opposite vertical polarities. A vertical strand therefore excludes just one detour.
private def leftHalf (cross : Block 6 6) : Block 60 96 :=
  let line := strip empty empty empty empty empty empty vertical empty empty empty
  let forkIn := strip empty empty empty empty topLeft across positive across topRight empty
  let branch := strip empty empty vertical empty empty empty vertical empty empty empty
  stack4 (stack line line line forkIn)
    (stack (strip across across takeDown across fork empty vertical empty merge across)
      (strip empty empty vertical empty bottomLeft across negative across bottomRight empty)
      branch branch)
    (stack (strip empty empty bottomLeft across across across cross across across
      across) line line forkIn)
    (stack (strip across across across across fork empty vertical empty merge
      across) (strip empty empty empty empty bottomLeft across negative across bottomRight
      empty) line line)

private def rightHalf (cross : Block 6 6) : Block 60 96 :=
  let line := strip empty empty empty empty vertical empty empty empty empty empty
  let low := strip empty empty bottomLeft across negative across bottomRight empty empty empty
  let branch := strip empty empty empty empty vertical empty empty empty vertical empty
  stack4 (stack line line line
      (strip empty empty topLeft across positive across topRight empty empty empty))
    (stack (strip across across fork empty vertical empty merge across across
      across) low line line)
    (stack (strip across across across across cross across across across
      topRight empty) branch branch
      (strip empty empty topLeft across positive across topRight empty vertical empty))
    (stack (strip across across fork empty vertical empty merge across takeUp across)
      low line line)

-- The two forks on the center path spend the rails together. Its first and second
-- encounters with the vertical pair test the literal; an absent literal tests opposites.
private def literal (s : Option Bool) : Block 120 96 :=
  (leftHalf (if s = some true then negative else positive)).right
    (rightHalf (if s = some false then positive else negative))

private def cap (b : Bool) : Block 120 6 :=
  (strip empty empty empty empty empty empty (if b then topLeft else bottomLeft)
    across across across).right
    (strip across across across across (if b then topRight else bottomRight)
      empty empty empty empty empty)

private def pins : Block 6 96 :=
  let line := stack empty empty empty empty
  let start := stack pin empty empty empty
  stack4 line start line start

public section

/-- The word carrying a common value on the two rails, at rows `6 * 4 + 3` and `6 * 12 + 3`. -/
@[expose] def rails (b : Bool) : ℕ := if b then 2 ^ 27 + 2 ^ 75 else 0

/-- The word carrying a common variable bit, at columns `6 * 6 + 3` and `6 * 14 + 3`. -/
@[expose] def strands (b : Bool) : ℕ := if b then 2 ^ 39 + 2 ^ 87 else 0

/-- A literal on two rails and two parallel copies of one variable. -/
def slot (s : Option Bool) : Panel := (literal s).panel

/-- The top (`true`) or bottom (`false`) connection tying the two copies of a variable. -/
def tie (b : Bool) : Panel := (cap b).panel

/-- Start both rails with the value one. -/
def start : Panel := pins.panel

/-- Padding the ends of the pin column uses a six-by-six empty panel. -/
def pad : Panel := empty.panel

/-- Each slot has width 120, height 96, and satisfies the staggering condition. -/
theorem slot_size (s : Option Bool) : (slot s).w = 120 ∧ (slot s).h = 96 ∧ (slot s).Staggered :=
  ⟨rfl, rfl, (literal s).stagger⟩

/-- Each end connection has width 120, height 6, and satisfies the staggering condition. -/
theorem tie_size (b : Bool) : (tie b).w = 120 ∧ (tie b).h = 6 ∧ (tie b).Staggered :=
  ⟨rfl, rfl, (cap b).stagger⟩

/-- The starting panel has width 6, height 96, and satisfies the staggering condition. -/
theorem start_size : start.w = 6 ∧ start.h = 96 ∧ start.Staggered := ⟨rfl, rfl, pins.stagger⟩

/-- The empty panel has width and height 6 and satisfies the staggering condition. -/
theorem pad_size : pad.w = 6 ∧ pad.h = 6 ∧ pad.Staggered := ⟨rfl, rfl, empty.stagger⟩

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Check all matched interfaces for the two halves of each of the three literal panels.
private theorem literal_check (s : Option Bool) : ∀ a t : Bool,
    (∀ p ∈ (literal s).table, p.l = rails a → p.u = strands t → p.d = strands t ∧
      (p.r = rails a ∨ (a = true ∧ s = some t ∧ p.r = 0))) ∧
    (⟨rails a, strands t, rails a, strands t⟩ : Profile) ∈ (literal s).table ∧
    (a = true → s = some t →
      (⟨rails a, strands t, 0, strands t⟩ : Profile) ∈ (literal s).table) := by
  rcases s with _ | (_ | _) <;> decide +kernel

/-- Given equal incoming rails and equal input strands, a slot passes the strands unchanged.
It either passes the rails unchanged or consumes both at a matching literal. -/
public theorem slot_iff (s : Option Bool) (a t : Bool) (r d : ℕ) :
    (slot s).Admits ⟨rails a, strands t, r, d⟩ ↔ d = strands t ∧
      (r = rails a ∨ (a = true ∧ s = some t ∧ r = 0)) := by
  rw [slot, ArraySpec.panel, ← (literal s).spec]
  obtain ⟨upper, pass, spend⟩ := literal_check s a t
  refine ⟨fun h => upper _ h rfl rfl, ?_⟩
  rintro ⟨rfl, rfl | ⟨ha, he, rfl⟩⟩
  · exact pass
  · exact spend ha he

/-- The top tie emits any doubled bit and has no other active boundary. -/
public theorem tie_top (p : Profile) : (tie true).Admits p ↔
    ∃ t, p = ⟨0, 0, 0, strands t⟩ := by
  rw [tie, ArraySpec.panel, ← (cap true).spec,
    show (cap true).table = [⟨0, 0, 0, strands true⟩, ⟨0, 0, 0, strands false⟩] by decide +kernel]
  simp [or_comm]

/-- The bottom tie accepts any doubled bit and has no other active boundary. -/
public theorem tie_bottom (p : Profile) : (tie false).Admits p ↔
    ∃ t, p = ⟨0, strands t, 0, 0⟩ := by
  rw [tie, ArraySpec.panel, ← (cap false).spec,
    show (cap false).table = [⟨0, strands true, 0, 0⟩, ⟨0, strands false, 0, 0⟩] by decide +kernel]
  simp [or_comm]

/-- The starting panel emits two ones on its right and no other bits. -/
public theorem start_iff (p : Profile) : start.Admits p ↔ p = ⟨0, 0, rails true, 0⟩ := by
  rw [start, ArraySpec.panel, ← pins.spec,
    show pins.table = [⟨0, 0, rails true, 0⟩] by decide +kernel, List.mem_singleton]

/-- The empty padding panel admits only the zero boundary. -/
public theorem pad_iff (p : Profile) : pad.Admits p ↔ p = ⟨0, 0, 0, 0⟩ := by
  rw [pad, ArraySpec.panel, ← empty.spec,
    show empty.table = [⟨0, 0, 0, 0⟩] by decide +kernel, List.mem_singleton]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid
