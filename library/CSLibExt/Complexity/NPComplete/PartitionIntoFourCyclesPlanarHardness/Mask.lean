/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Suppliers
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# The finite cell templates for the planar four-cycle reduction

A mask bit, the direction of the upper boundary, and the presence of the bottom cap
select the template. The port coordinates and the list of bends determine both the
integer chart and the assignment of wires to the three counting arrays. The finite
checks separate private sites from demands and propagate signs to the array inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar

open Switch (Tag Signed names readers opposing)

@[expose] public section

/-- Side indices 0, 1, 2 and 3 denote north, west, south and east. -/
abbrev Side := Fin 4

/-- A side with one of its four lane indices. -/
abbrev Contact := Side × Fin 4

/-- The first row joins adjacent pairs above the rest of the cell. -/
structure Mode where
  mask : Bool
  top : Fin 3
  bottom : Bool

/-- Two-port and three-port selectors and the four-port switch. -/
inductive Kind where
  | two | three | switch

/-- Number of ports of one supplier. -/
def Kind.ports : Kind → ℕ
  | .two => 2
  | .three => 3
  | .switch => 4

/-- Total number of vertices of one supplier, including its ports. -/
def Kind.size : Kind → ℕ
  | .two => 5
  | .three => 10
  | .switch => 4

/-- Number of private vertices before the port indices. -/
def Kind.core : Kind → ℕ
  | .two => 3
  | .three => 7
  | .switch => 0

/-- An integer coordinate pair in a cell chart. -/
abbrev Lattice := ℤ × ℤ

/-- Placement of the three-port selector in the reference triangle. -/
def hex (i : Fin 10) : Lattice :=
  [(0, 6), (2, 2), (6, 0), (7, 2), (6, 6), (2, 7), (4, 4), (0, 0), (12, 0), (0, 12)][i.val]

/-! ### Corridors between the eleven local charts -/

/-- Center of a signal module or counting array, or the origin for an unused index. -/
def center (i : ℕ) : Lattice :=
  [(0, 600), (-600, 0), (0, -600), (600, 0), (0, 0), (-200, 200), (-200, -200),
    (200, 200), (-240, 240), (-240, -240), (240, 240)].getD i (0, 0)

/-- Coordinates of a chart point in thousandths. -/
def scaled (p : Lattice) : Lattice := (1000 * p.1, 1000 * p.2)

/-- Ordered endpoints of a segment in an integer chart. -/
abbrev Arm := Lattice × Lattice

/-- The two ends of a corridor fan have the same set of lane midpoints. -/
def fan (i j k : ℕ) : List Arm :=
  let a := center i
  let b := center j
  (List.range k).flatMap fun t =>
    let δ := 2 * (t : ℤ) + 1 - k
    let mid := (500 * (a.1 + b.1) + δ * (a.2 - b.2),
                500 * (a.2 + b.2) + δ * (b.1 - a.1))
    [(scaled a, mid), (scaled b, mid)]

/-- Four lanes per side, turning north lanes toward the neighboring variable when required. -/
def walls (top : Fin 3) : List Arm :=
  [(-3 : ℤ), -1, 1, 3].flatMap fun k =>
    let north := if top = 0 then (k, 800) else (if top = 1 then 800 else -800, 600 + k)
    [(scaled (center 0), scaled north), (scaled (center 1), scaled (-800, k)),
     (scaled (center 2), scaled (k, -800)), (scaled (center 3), scaled (800, k))]

/-- Lane segments joining the eleven centers to their midpoints and boundary contacts. -/
def corridors (flag : Bool) (top : Fin 3) : List Arm :=
  fan 5 0 4 ++ fan 5 1 4 ++ fan 5 4 4 ++ fan 5 8 8 ++
  fan 6 1 4 ++ fan 6 4 4 ++ fan 6 2 4 ++ fan 6 9 8 ++
  fan 7 0 4 ++ fan 7 4 4 ++ fan 7 3 (if flag then 8 else 4) ++
  fan 7 10 (if flag then 4 else 8) ++ walls top

/-- Common multiple of the infinity norms of the half-lanes, with unit 1/1000. -/
def radiusUnit : ℤ := 392121061615735378897014313869600000

/-- Direction of an arm scaled by its integer infinity norm and the common radius unit. -/
def ray (e : Arm) : Lattice :=
  let x := e.2.1 - e.1.1
  let y := e.2.2 - e.1.2
  let s := radiusUnit / max |x| |y|
  (x * s, y * s)

/-- Clockwise order cut just before the twenty possible outlets on the upper side. -/
def angleKey (p : Lattice) : ℤ :=
  if p.2 = radiusUnit then
    if 10 * p.1 < radiusUnit then 8 * radiusUnit + p.1 else p.1
  else if p.1 = radiusUnit then 2 * radiusUnit - p.2
  else if p.2 = -radiusUnit then 4 * radiusUnit - p.1
  else 6 * radiusUnit + p.2

/-- Arms leaving the given center. -/
def legsAt (es : List Arm) (i : ℕ) : List Arm :=
  es.filter fun e => e.1 == scaled (center i)

/-- Number of earlier rays in the clockwise order of the list. -/
def rankAt (es : List Arm) (e : Arm) : ℕ :=
  (es.filter fun b => decide (angleKey (ray b) < angleKey (ray e))).length

/-- Integer scalar multiplication of a chart point. -/
def stretch (k : ℤ) (p : Lattice) : Lattice := (k * p.1, k * p.2)

/-- Bends from outlet `i` around the square annulus to the specified ray. -/
def turn (i : ℕ) (p : Lattice) : List Lattice :=
  let s := ((110 + 3 * (i : ℤ)) * (radiusUnit / 1000), radiusUnit)
  let cs := [(radiusUnit, radiusUnit), (radiusUnit, -radiusUnit),
    (-radiusUnit, -radiusUnit), (-radiusUnit, radiusUnit)]
  let via := cs.filter fun c => decide (angleKey s < angleKey c ∧ angleKey c < angleKey p)
  [stretch 40 s] ++ (([s] ++ via ++ [p]).map (stretch (70 - i))) ++ [stretch 80 p]

/-- Integer units per unit of the assembled drawing. -/
def unitScale := 40 * radiusUnit

/-- Three-port selector coordinates in the local counting-array chart. -/
def threeSite (k : Fin 10) : Lattice :=
  (-12 + 2 * (hex k).1, 12 - 2 * (hex k).2)

/-- A point a specified number of hundredths along a fan arm, in hundredths of a unit. -/
def spoke (c p : Lattice) (r : ℤ) : Lattice :=
  (100 * c.1 + r * (p.1 - c.1), 100 * c.2 + r * (p.2 - c.2))

/-- Sign choices for up to three four-port bundles, with the last choice repeated. -/
def bits3 (a b c : Bool) (k : ℕ) := if k = 0 then a else if k = 1 then b else c

/-! ### Supplier and bend labels in the common integer chart -/

/-- An incidence wire, with its interior bends in order followed by the receiving site. -/
structure Path where
  via : List Lattice
  goal : Lattice

/-- The kind, vertex locations and outgoing wires of one supplier. -/
structure UnitShape where
  kind : Kind
  vertex : ℕ → Lattice
  output : ℕ → Path

/-- Place a local integer drawing in the chart of the specified center. -/
def projectAt (i : ℕ) (unit : ℤ) (x : Lattice) : Lattice :=
  stretch unitScale (center i) + stretch (unitScale / unit) x

/-- The arm of the given rank at a center, with zero coordinates when absent. -/
def pickArm (es : List Arm) (i j : ℕ) : Arm :=
  let arms := legsAt es i
  (arms.find? fun e => rankAt arms e == j).getD ((0, 0), (0, 0))

/-- Translate the annular route for a lane to the given center. -/
def routeHalf (i j : ℕ) (a : Arm) : List Lattice :=
  (turn j (ray a)).map fun x => stretch unitScale (center i) + x

/-- Path to a boundary contact or through a pair of annuli to a first-row demand. -/
def across (t : Mode) (i j : ℕ) : Path :=
  let es := corridors t.mask t.top
  let e := pickArm es i j
  let start := routeHalf i j e
  let mid := stretch (unitScale / 1000) e.2
  match es.find? (fun a => a.2 == e.2 && a.1 != e.1) with
  | none => ⟨start, mid⟩
  | some a =>
    let c := if a.1 == scaled (center 5) then 5 else if a.1 == scaled (center 6) then 6 else 7
    let q := rankAt (legsAt es c) a
    ⟨start ++ mid :: (routeHalf c q a).reverse, projectAt c 24000 (2640 + 72 * (q : ℤ), 23964)⟩

/-- A cyclic four-port supplier obtained by truncating its four spokes. -/
def switchShape (place : Lattice → Lattice) (o : Lattice)
    (legs : List (Lattice × ℤ)) (walk : ℕ → Lattice → Path) : UnitShape :=
  let leg := fun j => legs.getD j ((0, 0), 0)
  ⟨.switch, fun j => place (spoke o (leg j).1 (leg j).2),
    fun j => walk j (place (stretch 100 (leg j).1))⟩

/-- Switches distributing one to three bundles, with optional pairwise inversion. -/
def distributeShapes (t : Mode) (i : ℕ) (r : Fin 3) (neg : ℕ → Bool) : List UnitShape :=
  let place := fun p => projectAt i 400000 (44000 + 3 * p.1, 400000 + 3 * p.2)
  let s := switchShape place
  let give := fun (j : ℕ) (p : Lattice) =>
    if neg (j / 4) then (⟨[], p⟩ : Path)
    else {across t i j with via := p :: (across t i j).via}
  let fixed := fun (_ : ℕ) (p : Lattice) => (⟨[], p⟩ : Path)
  let leaf := fun (x : ℤ) (k : ℕ) => s (x, -16)
    [((x - 4, -12), 15), ((x, -12), 25), ((x + 4, -12), 15), ((x, -20), 15)]
    (fun j p => if j < 3 then give (k + j) p else fixed j p)
  let base := if r = 0 then
      [s (6, -16) [((0, -12), 12), ((4, -12), 25), ((8, -12), 25), ((12, -12), 12)] give]
    else if r = 1 then
      [leaf 4 0, leaf 24 5,
       s (14, -16) [((12, -12), 20), ((16, -12), 20), ((15, -20), 20), ((13, -20), 20)]
         (fun j p => if j < 2 then give (3 + j) p else fixed j p),
       s (14, -28) [((4, -20), 8), ((13, -20), 20), ((15, -20), 20), ((24, -20), 8)] fixed]
    else
      [leaf 4 0, leaf 16 3, leaf 28 6, leaf 40 9,
       s (22, -28) [((4, -20), 8), ((16, -20), 16), ((28, -20), 16), ((40, -20), 8)] fixed]
  base ++ (List.range (2 * (r.val + 1))).flatMap fun k =>
    if neg (k / 2) then
      let x := 8 * (k : ℤ)
      [s (x + 2, -8) [((x, -12), 20), ((x + 4, -12), 20), ((x + 4, 0), 20), ((x, 0), 20)]
        (fun j p => if j < 2 then fixed j p else across t i (2 * k + (3 - j)))]
    else []

/-- The supplier and its possible destinations at a counting-array position. -/
def forkShapeAt (c j r : ℕ) : UnitShape :=
  let place := fun p : Lattice => projectAt c 24000
    (2676 + 72 * (j : ℤ) + p.1, 23928 - 72 * (r : ℤ) + p.2)
  let dest := fun k => place (if k = 0 then (-36, 36) else if k = 1 then (36, 36)
    else (-36, -36))
  let point := fun k => if r = 7 then
      [(0, 8), (0, 16), (0, 12), (-12, 12), (12, 12)].getD k (0, 0)
    else threeSite ⟨k % 10, Nat.mod_lt _ (by decide)⟩
  ⟨if r = 7 then .two else .three, place ∘ point, fun k => ⟨[], dest k⟩⟩

/-- List of suppliers of the indexed local chart in one template. -/
def supply (t : Mode) (i : ℕ) : List UnitShape :=
  let make := distributeShapes t i
  if i = 0 then make 2 (bits3 (t.top == 1) false (t.top != 1))
  else if i = 1 then make 2 (bits3 false false true)
  else if i = 3 ∧ t.mask then make 2 (bits3 false true true)
  else if i = 4 then make 2 (bits3 false false false)
  else if 5 ≤ i ∧ i ≤ 7 then
    (List.range 20).flatMap fun j => (List.range 8).map (forkShapeAt i j)
  else if i = 10 ∧ t.mask then make 0 (bits3 false false false)
  else make 1 (bits3 false false false)

/-- An extra switch attached to the four lower contacts of a final-row cell. -/
def bottomShape := switchShape (stretch (unitScale / 100)) (0, -900)
  [((-3, -800), 12), ((-1, -800), 25), ((1, -800), 25), ((3, -800), 12)] (fun _ p => ⟨[], p⟩)

/-- All signal modules of the cell, without the counters and optional cap. -/
def shell (flag : Bool) (top : Fin 3) :=
  [0, 1, 2, 3, 4, 8, 9, 10].flatMap (supply ⟨flag, top, false⟩)

/-- Signal modules followed by the three counting arrays. -/
def coreShapes (flag : Bool) (top : Fin 3) :=
  shell flag top ++ [5, 6, 7].flatMap (supply ⟨flag, top, false⟩)

/-- The suppliers of the complete cell in their numbering order. -/
def cellShapes (t : Mode) := coreShapes t.mask t.top ++
  if t.bottom then [bottomShape] else []

/-- The supplier vertices and all intermediate bends, excluding the destination sites. -/
def UnitShape.priv (s : UnitShape) : List Lattice :=
  (List.range s.kind.size).map s.vertex ++
    (List.range s.kind.ports).flatMap fun j => (s.output j).via

/-- One destination site per outgoing port of the supplier. -/
def UnitShape.demands (s : UnitShape) : List Lattice :=
  (List.range s.kind.ports).map fun j => (s.output j).goal

/-- Check for repeated entries of the first list and overlap with the second. -/
def distinctFrom {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | x :: xs, ys => !xs.contains x && !ys.contains x && distinctFrom xs ys

/-- Partition the lists by tag bits, then compare the original entries within each bucket. -/
def partitionCheck {α : Type} (check : List α → List α → Bool) (tag : α → ℕ) :
    ℕ → List α → List α → Bool
  | 0, xs, ys => check xs ys
  | n + 1, xs, ys =>
    let test := fun x => (tag x / 2 ^ n) % 2 == 0
    let (xl, xr) := xs.partition test
    let (yl, yr) := ys.partition test
    partitionCheck check tag n xl yl && partitionCheck check tag n xr yr

/-- Bucket index used to split the comparisons of integer sites. -/
def bucket (a : Lattice) : ℕ := ((a.1 * 67 + a.2 * 197) % 65521).toNat

/-- Check uniqueness of private sites and their disjointness from all destinations. -/
def siteCheck (l : List UnitShape) : Bool :=
  partitionCheck distinctFrom bucket 10 (l.flatMap UnitShape.priv) (l.flatMap UnitShape.demands)

/-- Integer coordinates for an exterior contact, accounting for paired north lanes. -/
def contactPt (t : Mode) (c : Contact) : Lattice :=
  let s : ℤ := 2 * (c.2.val : ℤ) - 3
  stretch unitScale (if c.1 = 0 then
    if t.top = 0 then (s, 800) else (if t.top = 1 then 800 else -800, 600 + s)
    else if c.1 = 1 then (-800, s) else if c.1 = 2 then (s, -800) else (800, s))

/-- All sixteen boundary sites of the template. -/
def border (t : Mode) := (List.finRange 4).flatMap fun i =>
  (List.finRange 4).map fun j => contactPt t (i, j)

section Sites
set_option Elab.async false
set_option maxRecDepth 20000

set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesFalse0 : siteCheck (cellShapes ⟨false, 0, true⟩) = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesFalse1 : siteCheck (cellShapes ⟨false, 1, true⟩) = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesFalse2 : siteCheck (cellShapes ⟨false, 2, true⟩) = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesTrue0 : siteCheck (cellShapes ⟨true, 0, true⟩) = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesTrue1 : siteCheck (cellShapes ⟨true, 1, true⟩) = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel partitions every private site and demand of a full capped cell into buckets.
private theorem sitesTrue2 : siteCheck (cellShapes ⟨true, 2, true⟩) = true := by decide +kernel

end Sites

/-- The six capped layouts have distinct private sites disjoint from every demand. -/
theorem sites_ok (flag : Bool) (i : Fin 3) :
    siteCheck (cellShapes ⟨flag, i, true⟩) = true := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> cases flag
  · exact sitesFalse0
  · exact sitesTrue0
  · exact sitesFalse1
  · exact sitesTrue1
  · exact sitesFalse2
  · exact sitesTrue2

/-! ### Signed terminals and switch propagation -/

/-- Coordinate of a demand in a counting array, with column 20 reserved for exits. -/
def boxSite (i j r : ℕ) : Lattice :=
  projectAt i 24000 (2640 + 72 * (j : ℤ), 23964 - 72 * (r : ℤ))

/-- Signal distributors and the optional bottom switch. -/
def switches (t : Mode) := shell t.mask t.top ++ if t.bottom then [bottomShape] else []

/-- Destination lists of the switches, one row per switch. -/
def rowsOf (t : Mode) := (switches t).map UnitShape.demands

/-- Signed signal tags for a distributor, its central switch, and its inverters. -/
def codes (i : ℕ) (leaves inverters : ℕ) : List Tag :=
  [⟨i, false, 0⟩] ++ List.replicate (leaves - 1) ⟨i, false, 2⟩ ++
    (if leaves = 1 then [] else [⟨i, true, 1⟩]) ++ List.replicate inverters ⟨i, true, 3⟩

/-- Signed input name and propagation rank for each switch of the cell. -/
def tags (t : Mode) :=
  codes 0 4 2 ++ codes 1 4 2 ++ codes 2 3 0 ++
  (if t.mask then codes 3 4 4 else codes 3 3 0) ++
  codes 4 4 0 ++ codes 8 3 0 ++ codes 9 3 0 ++
  (if t.mask then codes 10 1 0 else codes 10 3 0) ++ (if t.bottom then codes 11 1 0 else [])

/-- Index of the root switch for each signal name used by the template. -/
def roots (t : Mode) (i : ℕ) : ℕ :=
  (if t.mask then [0, 7, 14, 18, 27, 0, 0, 0, 32, 36, 40, 41]
   else [0, 7, 14, 18, 22, 0, 0, 0, 27, 31, 35, 39]).getD i 0

/-- Whether the vertical coordinate lies in one of the two bands containing the arrays. -/
def band (x : Lattice) :=
  decide (199 * unitScale ≤ |x.2| ∧ |x.2| ≤ 201 * unitScale)

/-- A switch destination outside both the array bands and the boundary list. -/
def relay (t : Mode) (x : Lattice) := !band x && !(border t).contains x

/-- The twenty possible input demands of each of the three arrays. -/
def topSites := [5, 6, 7].flatMap fun i => (List.range 20).map fun j => boxSite i j 0

/-- The five signed operand bundles in a counter, in order from left to right. -/
def operands (flag : Bool) (c : ℕ) : List Signed :=
  if c = 5 then [(0, false), (4, false), (1, false), (8, false), (8, false)]
  else if c = 6 then [(4, false), (2, false), (9, false), (9, false), (1, false)]
  else if flag then [(10, false), (3, true), (3, true), (4, false), (0, false)]
  else [(10, false), (10, false), (3, false), (4, false), (0, false)]

/-- The signed operand attached to one of the twenty input columns. -/
def operand (t : Mode) (i j : ℕ) : Signed := (operands t.mask i).getD (j / 4) (0, false)

/-- The signed contributions at a boundary lane, including the optional cap. -/
def boundarySigns (t : Mode) (s : Side) : List Signed :=
  [(s.val, decide (s.val < 2))] ++ if s = 2 ∧ t.bottom then [(11, false)] else []

/-- The list of signed switch inputs arriving at the given site. -/
def symbols (t : Mode) (x : Lattice) := names (tags t) (readers x (rowsOf t))

/-- Check the relay links, signs, and multiplicities at the array and boundary contacts. -/
def interfaceCheck (t : Mode) :=
  (switches t).all (fun s => decide (s.kind.ports = 4)) &&
  Switch.linked (rowsOf t) (tags t) (roots t) (relay t) &&
  (rowsOf t).flatten.all (fun p => if band p then topSites.contains p
    else (border t).contains p || opposing (symbols t p)) &&
  ([5, 6, 7].all fun i => (List.range 20).all fun j =>
    decide (symbols t (boxSite i j 0) = [operand t i j])) &&
  ((List.finRange 4).all fun a => (List.finRange 4).all fun k =>
    decide (symbols t (contactPt t (a, k)) = boundarySigns t a))

section Interfaces
set_option Elab.async false
set_option maxRecDepth 20000

set_option maxHeartbeats 32000000 in
-- The kernel traces every switch output in all six boundary configurations of this mask.
/-- The interface check holds for both bottom cases and every north mode with mask zero. -/
theorem interface_false : ∀ i : Fin 3, ∀ b : Bool, interfaceCheck ⟨false, i, b⟩ = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
-- The kernel traces every switch output in all six boundary configurations of this mask.
/-- The interface check holds for both bottom cases and every north mode with mask one. -/
theorem interface_true : ∀ i : Fin 3, ∀ b : Bool, interfaceCheck ⟨true, i, b⟩ = true := by
  decide +kernel

end Interfaces

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar
