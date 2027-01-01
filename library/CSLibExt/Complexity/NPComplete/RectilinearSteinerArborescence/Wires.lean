/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Patches

/-!
# Local support along an oblique wire

Represent a filling by the holes it leaves in an otherwise occupied lattice. A site cannot
be occupied if its west and south neighbors are both holes. This condition also tests
points of the surrounding lattice, not just the interiors of the rectangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

/-- A list of lattice sites together with the list of holes specified by a filling. -/
structure Footprint where
  sites : List Site
  holes : List Site

namespace Footprint

/-- Concatenate the two site lists and the two hole lists in the same order. -/
def join (a b : Footprint) : Footprint := ⟨a.sites ++ b.sites, a.holes ++ b.holes⟩

/-- Map every site and every hole through the supplied coordinate function. -/
def place (a : Footprint) (f : Site → Site) : Footprint := ⟨a.sites.map f, a.holes.map f⟩

/-- Use all patch cells as sites and mark the zero bits of the supplied columns as holes,
treating a missing column as zero. -/
def ofCols (g : Patch) (cols : List ℕ) : Footprint :=
  ⟨g.cells, g.cells.filter fun z => !((cols[z.1.toNat]?).getD 0).testBit z.2.toNat⟩

/-- The sites are duplicate-free, and any lattice point whose left and lower neighbors are both
holes is itself a hole. -/
def Sound (a : Footprint) : Prop :=
  a.sites.Nodup ∧ ∀ z : Site, left z ∈ a.holes → below z ∈ a.holes → z ∈ a.holes

-- A collision would only make the disjointness test fail (List.Nodup.of_map).
private def index (p : Site) : ℕ := (p.1 + 20).toNat * 40 + (p.2 + 20).toNat

private def check (a : Footprint) : Bool :=
  decide (a.sites.map index).Nodup && a.holes.all fun p =>
    !a.holes.contains (p.1 + 1, p.2 - 1) || a.holes.contains (p.1 + 1, p.2)

private theorem sound_of_check (a : Footprint) (ha : a.check = true) : a.Sound := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at ha
  refine ⟨List.Nodup.of_map index ha.1, fun z hl hb => ?_⟩
  have h := ha.2 (left z) hl
  simp only [left, sub_add_cancel, Prod.mk.eta] at h
  exact h.resolve_left (not_not.mpr hb)

/-- For the four wire templates, the input is at the origin and `out` specifies
whether `(r, -d)` is occupied. -/
def leg (r d : ℕ) (out : Bool) : Footprint :=
  let masks := if out then List.replicate (r - 1) 0 ++ [2 ^ (r + 1) - 1]
    else List.replicate r (2 ^ r)
  (ofCols (Patch.step r d) masks).place fun p => (p.1 + 1, p.2 - r)

/-- For displacement and drop in `(1, 1)`, `(2, 1)`, `(3, 1)` or `(2, 2)`, either output bit
gives a sound leg. -/
theorem leg_sound (r d : ℕ) (b : Bool)
    (h : (r, d) ∈ [(1, 1), (2, 1), (3, 1), (2, 2)]) : (leg r d b).Sound := by
  apply sound_of_check
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases b <;> decide +kernel

/-- Place a second leg at the end of the first with the opposite output bit and join their
footprints. -/
def successive (r d r' d' : ℕ) (b : Bool) : Footprint :=
  (leg r d b).join ((leg r' d' (!b)).place fun p => (p.1 + r, p.2 - d))

/-- For either initial bit, two successive legs are sound if each move belongs to `[(1, 1), (2,
1), (3, 1), (2, 2)]` and a first drop of two implies a second width of one. -/
theorem successive_sound (r d r' d' : ℕ) (b : Bool)
    (h : (r, d) ∈ [(1, 1), (2, 1), (3, 1), (2, 2)])
    (h' : (r', d') ∈ [(1, 1), (2, 1), (3, 1), (2, 2)])
    (hd : d = 2 → r' = 1) : (successive r d r' d' b).Sound := by
  apply sound_of_check
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h'
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    first | solve | omega | cases b <;> decide +kernel

/-- At an offset below `n`, place six alternating legs of displacement two and drop one using
the indicated direction, orientation and bit. Return an empty footprint otherwise. -/
def ray (n offset : ℕ) (incoming vertical bit : Bool) : Footprint :=
  if offset < n then
    ((List.range 6).map fun (j : ℕ) =>
      let x : ℤ := if incoming then -3 - 2 * (j : ℤ) else (n : ℤ) - 1 + 2 * (j : ℤ)
      let y : ℤ := if incoming then (offset : ℤ) + 1 + (j : ℤ) else (offset : ℤ) - (j : ℤ)
      let b := (bit ^^ (!incoming)) ^^ j.testBit 0
      (leg 2 1 b).place fun p =>
        if vertical then (y + p.2, x + p.1) else (x + p.1, y + p.2)).foldr join ⟨[], []⟩
  else ⟨[], []⟩

/-- Join the column filling to four rays selected by the offsets, width and corresponding bits
of the port code. -/
def collar (g : Patch) (k : ℕ) (cols : List ℕ) : Footprint :=
  let W := ray g.width g.west true false (k.testBit 0)
  let S := ray g.width g.south true true (k.testBit 1)
  let E := ray g.width g.east false false (k.testBit 2)
  let N := ray g.width g.north false true (k.testBit 3)
  (ofCols g cols).join ((W.join S).join (E.join N))

private def checkCollar (g : Patch) : Bool :=
  g.fills.all (fun v => (collar g v.1 v.2).check)

set_option maxHeartbeats 1800000 in
-- Check one square at a time so no kernel computation spans all fifteen fillings.
private theorem check_collar (g : Patch) (h : g ∈ Patch.squares) : checkCollar g = true := by
  simp only [Patch.squares, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals as_aux_lemma => decide +kernel

/-- Each listed filling of a basic square remains supported, with disjoint sites,
when the first six ordinary steps are attached at every active port. -/
theorem collar_sound (g : Patch) (h : g ∈ Patch.squares) (k : ℕ) (cols : List ℕ)
    (hk : (k, cols) ∈ g.fills) : (collar g k cols).Sound := by
  have hcheck := check_collar g h
  rw [checkCollar, List.all_eq_true] at hcheck
  exact sound_of_check _ (hcheck (k, cols) hk)

end Footprint

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
