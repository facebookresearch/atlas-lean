/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Encode

/-!
# Emission of physical sites and the budget

The local coordinates are signed, but only finitely many templates occur. Store each
coordinate as a difference of two naturals. Translate before subtracting. This computes
the nonnegative coordinates of every site in the physical array.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding PolyRaw
open Logic Layout Diagram
open Herugolf renaming cell → up

/-- Two signed coordinates, each represented as a difference of natural numbers. -/
private abbrev Offset := (ℕ × ℕ) × (ℕ × ℕ)

/-- Record the positive and negative parts of both coordinates of a site. -/
private def parts (z : Site) : Offset := ((z.1.toNat, (-z.1).toNat), (z.2.toNat, (-z.2).toNat))

/-- Add a local offset to the slot origin, truncating negative coordinates to zero. -/
private def translate (q : Slot × Offset) : Point :=
  let m := gap q.1.1
  let i := q.1.2.1
  let j := q.1.2.2
  (m + 192*j + 96*i + q.2.1.1 - q.2.1.2, m + q.2.2.1 - (192*i + 96*j + q.2.2.2))

/-- Lay out the pieces of the sheet using the width determined by the input word. -/
def plan (q : Key) := draw (cols q) q.2

/-- Collect the sites selected by `b` from every piece and convert them to grid points. -/
def listing (b : Piece → List Site) (q : Key) := ((plan q).flatMap b).map down

/-- List the points of the square outside the cells of the plan. -/
def exterior (q : Key) := (square (side q)).filter fun p => !decide (p ∈ listing Piece.cells q)

/-- Append the forced sites of the pieces to the exterior points. -/
def required (q : Key) := exterior q ++ listing Piece.forced q

/-- Add the piece fees to twice the predecessor of the exterior list length. -/
def amount (q : Key) := 2 * ((exterior q).length - 1) + cost (plan q)

/-- Double the required coordinates and pair them with the computed budget. -/
def output (q : Key) := doubled (required q) (amount q)

private theorem translate_eq (q : Slot) (z : Site) :
    translate (q, parts z) = down ((atIndex (gap q.1) q.2).atSite z) := by
  simp only [translate, parts, atIndex, Layout.shift, Frame.atSite, loc, anchor, Prod.add_def, down,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  omega

private theorem translateRaw : PolyRaw translate := by
  have hm : PolyRaw (fun q : Slot × Offset => gap q.1.1) := comp (comp fst fst) gapRaw
  have hi : PolyRaw (fun q : Slot × Offset => q.1.2.1) := comp (f := Prod.fst) fst snd_fst
  have hj : PolyRaw (fun q : Slot × Offset => q.1.2.2) := comp (f := Prod.fst) fst snd_snd
  exact pair
    (natSub (natAdd (natAdd (natAdd hm (natMul (const 192) hj)) (natMul (const 96) hi))
      (comp snd_fst fst)) (comp snd_fst snd))
    (natSub (natAdd hm (comp snd_snd fst)) (natAdd (natAdd (natMul (const 192) hi)
      (natMul (const 96) hj)) (comp snd_snd snd)))

private theorem unit_norm (t : Gate) : unitPlan (normGate t) = unitPlan t := by
  simp [unitPlan, normGate]

private theorem listingRaw (f : Piece → List Site)
    (hf : ∀ u b, f (Frame.carry u b) = (f b).map u.atSite) : PolyRaw (listing f) := by
  let tab := fun t => ((unitPlan t).flatMap f).map parts
  have ht : PolyRaw tab := tableRaw tab fun t => by simp only [tab, unit_norm]
  have hz := listMap (f := fun z o => translate (z, o)) (centerRaw.comp ht) translateRaw
  refine (listFlatMap (f := fun q ij => (tab (center (q, ij))).map fun o =>
    translate ((q, ij), o)) slotsRaw hz).congr fun q => ?_
  simp only [listing, plan, draw, localPlan, cell, slots, tab, center, gap,
    List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
    translate_eq, hf]

private theorem exteriorRaw : PolyRaw exterior := by
  exact PolyRaw.filter_comp (p := fun q p => !decide (p ∈ listing Piece.cells q)) squareRaw
    (PolyRaw.not_comp (PolyRaw.decide_mem snd
      (comp fst (listingRaw Piece.cells Frame.carry_cells))))

private theorem costRaw : PolyRaw (fun q => cost (plan q)) := by
  have ht := tableRaw (fun t => (unitPlan t).map Piece.fee) fun t => by rw [unit_norm]
  have hm := listFlatMap (f := fun q ij => (unitPlan (center (q, ij))).map Piece.fee)
    slotsRaw (centerRaw.comp ht)
  refine (hm.comp PolyRaw.listSumNat).congr fun q => ?_
  simp only [cost, plan, draw, slots, localPlan, cell, center, List.map_flatMap, List.map_map]
  rfl

/-- Computing the doubled terminal list and its budget takes raw polynomial time. -/
theorem outputRaw : PolyRaw output := by
  have hr : PolyRaw required := append exteriorRaw (listingRaw Piece.forced Frame.carry_forced)
  have ha : PolyRaw amount := natAdd (natMul (const 2)
    (natSub (exteriorRaw.comp PolyRaw.length) (const 1))) costRaw
  have hf : PolyRaw (fun z : Key × Point => (2 * z.2.1, 2 * z.2.2)) :=
    pair (natMul (const 2) snd_fst) (natMul (const 2) snd_snd)
  have hp := listMap (f := fun (_ : Key) (p : Point) => (2 * p.1, 2 * p.2)) hr hf
  exact hp.pair ha

private theorem exterior_eq (q : Key) : exterior q = (ground (side q) (plan q)).map down := by
  have he (p : Point) : p ∈ listing Piece.cells q ↔ up p ∈ (plan q).flatMap Piece.cells := by
    constructor
    · intro hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      have hi := interior (cols q) q.2 z hz
      have hu : up (down z) = z := by
        simp only [up, down]
        apply Prod.ext <;> simp only <;> omega
      rw [hu]
      exact hz
    · intro hp
      simpa [up, down, listing] using List.mem_map_of_mem (f := down) hp
  have hu : down ∘ up = id := by funext p; simp [up, down]
  rw [ground, board, List.filter_map, List.map_map, hu, List.map_id]
  apply List.filter_congr
  intro p _
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, he]

/-- For every key, the emitted instance doubles the coordinates of the plan’s terminals
and uses its budget on the square of side `side q`. -/
theorem output_eq (q : Key) : output q =
    doubled (terminals (side q) (plan q)) (budget (side q) (plan q)) := by
  simp only [output, amount, required, listing, exterior_eq, terminals, budget, List.length_map,
    List.map_append]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit
