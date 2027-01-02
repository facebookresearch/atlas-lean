/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Band

/-!
# A square with its incident arms

Work before any reflection of the square. Each incoming arm is indexed by the offset of
its input, and each outgoing arm by the width of the square minus two. The sign mask is
in external order, so the indices used to read it are exchanged for a reflected square.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram Logic

/-- A central patch with a transposition flag and external sign mask. -/
structure Star where
  g : Patch
  flip : Bool
  sign : ℕ

namespace Star

variable (a : Star)

/-- The west input band, active for an in-range west offset and signed according to the
transposition flag. -/
def W : Band := ⟨⟨true, a.g.west, a.sign.testBit (if a.flip then 1 else 0)⟩,
  decide (a.g.west < a.g.height)⟩

/-- The south input band before transposition, active for an in-range south offset with the
corresponding external sign. -/
def S : Band := ⟨⟨true, a.g.south, a.sign.testBit (if a.flip then 0 else 1)⟩,
  decide (a.g.south < a.g.width)⟩

/-- The east output band, indexed by the width minus two and active for an in-range east offset,
with the corresponding external sign. -/
def E : Band := ⟨⟨false, a.g.width - 2, a.sign.testBit (if a.flip then 3 else 2)⟩,
  decide (a.g.east < a.g.height)⟩

/-- The north output band before transposition, indexed by the width minus two and active for an
in-range north offset, with the corresponding external sign. -/
def N : Band := ⟨⟨false, a.g.width - 2, a.sign.testBit (if a.flip then 2 else 3)⟩,
  decide (a.g.north < a.g.width)⟩

/-- The central patch in the identity frame. -/
def center : Piece := ⟨a.g, shift (0, 0)⟩

/-- The central piece followed by the west, south, east and north bands, transposing the two
vertical bands. -/
def pieces : List Piece := [a.center] ++
  ((a.W.parts ++ a.S.parts.map transpose.carry) ++ (a.E.parts ++ a.N.parts.map transpose.carry))

/-- Read the low four code bits in west, south, east and north order through the signed bands,
leaving inactive ports absent. -/
def profile (k : ℕ) : Pins :=
  ⟨a.W.signal (k.testBit 0), a.S.signal (k.testBit 1),
   a.E.signal (k.testBit 2), a.N.signal (k.testBit 3)⟩

/-- Join the central column filling to the four marked arms for the code, transposing the
vertical arms. -/
def figure (k : ℕ) (cols : List ℕ) : Footprint :=
  (ofCols a.g cols).join (((a.W.mark (k.testBit 0)).join
    ((a.S.mark (k.testBit 1)).place transpose.atSite)).join
      ((a.E.mark (k.testBit 2)).join ((a.N.mark (k.testBit 3)).place transpose.atSite)))

/-- The center is a listed square of side three to five with cells in the coordinate range zero
through four. All bands are valid, and each active output has offset one. -/
structure Valid : Prop where
  member : a.g ∈ Patch.squares
  size : 3 ≤ a.g.width ∧ a.g.width ≤ 5
  square : a.g.height = a.g.width
  west : a.W.Valid
  south : a.S.Valid
  east : a.E.Valid
  north : a.N.Valid
  eOne : a.g.east < a.g.height → a.g.east = 1
  nOne : a.g.north < a.g.width → a.g.north = 1
  coords : ∀ z ∈ a.g.cells, 0 ≤ z.1 ∧ z.1 ≤ 4 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4

variable {a}

/-- If the central patch is among the listed squares, the star satisfies all validity conditions
for any orientation and sign mask. -/
theorem valid (h : a.g ∈ Patch.squares) : a.Valid := by
  obtain ⟨g, v, m⟩ := a
  change g ∈ Patch.squares at h
  have hc : g.cells.all (fun z => decide (0 ≤ z.1 ∧ z.1 ≤ 4 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4)) = true := by
    simp only [Patch.squares, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z hz =>
    of_decide_eq_true (List.all_eq_true.mp hc z hz)⟩
  all_goals
    simp only [Patch.squares, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Band.Valid, Arm.Valid, W, S, E, N, Patch.width]

/-- Every piece in a valid star uses a basic patch. -/
theorem legal (h : a.Valid) : Legal a.pieces := by
  have hc : Legal [a.center] := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact List.mem_append_left _ h.member
  simp only [pieces, Legal, List.forall_mem_append, List.forall_mem_map]
  exact ⟨hc, ⟨⟨Band.legal h.west, Band.legal h.south⟩,
    ⟨Band.legal h.east, Band.legal h.north⟩⟩⟩

/-- Translation by the origin acts as the identity on sites. -/
theorem identity_frame : (shift (0, 0)).atSite = id := by
  funext p
  simp [shift, Frame.atSite]

/-- For any code and column masks, the sites of the figure are exactly the concatenated cell
lists of the star's pieces. -/
theorem sites (a : Star) (k : ℕ) (cols : List ℕ) :
    (a.figure k cols).sites = a.pieces.flatMap Piece.cells := by
  have he : a.center.cells = a.g.cells := by
    rw [Piece.cells, center]
    exact (congrArg (fun f => a.g.cells.map f) identity_frame).trans (List.map_id _)
  simp only [figure, join, ofCols, place, Band.sites, pieces, List.flatMap_append,
    List.flatMap_singleton, he, Frame.carry_sites]

private theorem incoming_stub {n i : ℕ} (hi : i < n) (b t : Bool) :
    (Band.mk ⟨true, i, t⟩ true).stub b = ray n i true false b := by
  simp only [Band.stub, Arm.tip, ray, hi, ↓reduceIte, Nat.lt_succ_self]

private theorem outgoing_stub {n : ℕ} (hn : 3 ≤ n) (b t : Bool) :
    (Band.mk ⟨false, n - 2, t⟩ true).stub b = ray n 1 false false b := by
  simp only [Band.stub, Arm.tip, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_add_cancel (by omega : 2 ≤ n)]

private theorem ray_swap (n i : ℕ) (d b : Bool) :
    (ray n i d false b).place transpose.atSite = ray n i d true b := by
  unfold ray
  split
  · generalize List.range 6 = L
    induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.map_cons, List.foldr_cons, Bool.false_eq_true, ↓reduceIte]
      have he (A B : Footprint) : (A.join B).place transpose.atSite =
          (A.place transpose.atSite).join (B.place transpose.atSite) := by
        simp only [join, place, List.map_append]
      rw [he]
      refine congrArg₂ join ?_ ih
      simp only [place, List.map_map, Function.comp_def, transpose_at, Prod.swap]
  · rfl

/-- For a valid star and any code and column masks, the collar is the central filling joined to
the four band stubs with the vertical stubs transposed. -/
theorem collar_eq (h : a.Valid) (k : ℕ) (cols : List ℕ) :
    collar a.g k cols = (ofCols a.g cols).join (((a.W.stub (k.testBit 0)).join
      ((a.S.stub (k.testBit 1)).place transpose.atSite)).join
        ((a.E.stub (k.testBit 2)).join ((a.N.stub (k.testBit 3)).place transpose.atSite))) := by
  have iw (i : ℕ) (b t : Bool) :
      (Band.mk ⟨true, i, t⟩ (decide (i < a.g.width))).stub b = ray a.g.width i true false b := by
    by_cases hi : i < a.g.width
    · rw [decide_eq_true hi, incoming_stub hi]
    · simp [Band.stub, ray, hi]
  have ow (i : ℕ) (b t : Bool) (hi : i < a.g.width → i = 1) :
      (Band.mk ⟨false, a.g.width - 2, t⟩ (decide (i < a.g.width))).stub b =
        ray a.g.width i false false b := by
    by_cases he : i < a.g.width
    · rw [decide_eq_true he, outgoing_stub h.size.1, hi he]
    · simp [Band.stub, ray, he]
  have he : a.g.east < a.g.width → a.g.east = 1 := by rw [← h.square]; exact h.eOne
  simp only [collar, W, S, E, N, h.square, iw, ow _ _ _ he, ow _ _ _ h.nOne, ray_swap]

/-- In a valid star with an active east band, the arm starts at the central patch's east port. -/
theorem east_inner (h : a.Valid) (he : a.E.live = true) : a.E.arm.start = a.g.e := by
  have he' := h.eOne (of_decide_eq_true he)
  have := h.size
  simp only [E, Arm.start, Bool.false_eq_true, ↓reduceIte, Patch.e, Prod.mk.injEq]
  omega

/-- In a valid star with an active north band, the transposed arm starts at the central patch's
north port. -/
theorem north_inner (h : a.Valid) (hn : a.N.live = true) :
    transpose.atSite a.N.arm.start = a.g.n := by
  have hn' := h.nOne (of_decide_eq_true hn)
  have := h.size
  simp only [N, Arm.start, Bool.false_eq_true, ↓reduceIte, Patch.n, Prod.mk.injEq,
    transpose_at, Prod.swap, h.square]
  omega

end Star

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
