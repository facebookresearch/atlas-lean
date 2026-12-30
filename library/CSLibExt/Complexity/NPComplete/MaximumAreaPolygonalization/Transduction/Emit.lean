/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Array
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Flags
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Encoding the drawing from two unary fields and a mask

The two fields give the list lengths for the traversal. Flattening the
site blocks supplies the ordinary points. The block count enters
the formula for the deficit allowance. The header calculation works for zero
dimensions and does not inspect the mask length.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α : Type} [BitstringEncoding α] {d : α → Drawing}

private theorem vertexTime (hm : PolyInt (fun a => far (d a).bound))
    (hr : PolyInt (fun a => rise (d a))) (hs : Raw (fun a => blocks (d a))) :
    Raw (fun a => (vertices (d a)).map code) := by
  have h₁ : PolyPoint (fun a => (far (d a).bound, -far (d a).bound)) := ⟨hm, hm.neg⟩
  have h₂ : PolyPoint (fun a => (far (d a).bound, far (d a).bound)) := ⟨hm, hm⟩
  have h₃ : PolyPoint (fun a => (0, rise (d a))) := ⟨.const 0, hr⟩
  have h := h₁.encode.cons (h₂.encode.cons (h₃.encode.cons (.const [code (0, 0)])))
  refine (h.append (hs.comp .flatten)).congr fun a => ?_
  simp only [vertices, blocks, List.map_append, List.map_cons, List.map_nil,
    List.map_flatMap]
  rw [List.flatMap_def]

private theorem drawingTime (hb : Raw (fun a => (d a).bound))
    (hw : PolyPoint (fun a => (d a).start.wire)) (hs : Raw (fun a => blocks (d a))) :
    Raw (fun a => instanceOf (d a)) := by
  have hn : PolyInt (fun a => scale (d a).bound) := (PolyInt.cast hb).pow 50
  have hm : PolyInt (fun a => far (d a).bound) := hn.pow 1700
  have hr : PolyInt (fun a => rise (d a)) :=
    (hn.pow 70).mul (hn.round (hw.coarseTime hb).1)
  have hl : Raw (fun a => (d a).rest.length) :=
    (hs.comp .length).congr fun a => by simp [blocks]
  have hg : PolyInt (fun a => budget (d a)) :=
    (((PolyInt.const 2).mul (.cast hl)).add (.const 1)).mul (hn.pow 780)
  have ha := (((PolyInt.const 2).mul (hm.pow 2)).add (hm.mul hr)).sub hg
  exact (vertexTime hm hr hs).pair ((ha.1.pair ha.2).pair (.const 2))

private theorem instanceTime (t : Table) {rows cols mask : α → List Bool}
    (hr : Raw rows) (hc : Raw cols) (hb : Raw mask) :
    Raw (fun a => instanceOf (draw t (rows a).length (cols a).length (mask a))) := by
  have hm := hr.comp .length
  have hn := hc.comp .length
  have hw := (shiftTime t hm hn (.const 0) (.const 0)).add (.const t.attach)
  exact drawingTime (d := fun a => draw t (rows a).length (cols a).length (mask a))
    (boundTime t hm hn mask) hw (blocksTime t hr hc hb)

open RectilinearTravelingSalesman.Emit (header header_eq poly_header)

private theorem fieldTime (front : Bool) : Raw (header front) := .of_bits (poly_header front)

/-- Read the two unary dimensions and use the remaining bits as the mask
to emit the drawing for a fixed table. -/
def render (t : Table) (w : List Bool) : List Bool :=
  let r := header false w
  emit t (header true r).length (header true w).length (header false r)

/-- On an encoded header and any mask, rendering gives exactly `emit` at
the specified dimensions. -/
theorem render_encode (t : Table) (m n : ℕ) (b : List Bool) :
    render t (Cells.encode m n b) = emit t m n b := by
  simp [render, Cells.encode, header_eq]

/-- For any fixed table, rendering is polynomial-time on all bit strings. -/
theorem renderTime (t : Table) : Cslib.Complexity.IsPolyTime (render t) := by
  have h := instanceTime t ((fieldTime false).comp (fieldTime true)) (fieldTime true)
    ((fieldTime false).comp (fieldTime false))
  have he := h.isPolyTime.comp Complexity.KeyTheorems.PHCollapse.polyEncode
  rw [Function.comp_def] at he
  unfold render emit
  exact he

/-- For a fixed table, padding, normalizing and then rendering is
polynomial-time on all bit strings. -/
theorem paddedTime (t : Table) : Cslib.Complexity.IsPolyTime
    (render t ∘ Cells.normalize ∘ DominatingSetPartialGrid.PadDense.padDense) := by
  have hn : Raw Cells.normalize :=
    (Cslib.Complexity.PolynomialEncoding.PolyRaw.of_bits
      Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIsEmpty).ite
      (.const (Cells.encode 1 1 [true, false])) .id
  exact (DominatingSetPartialGrid.PadDense.isPolyTime_padDense.comp hn.isPolyTime).comp
    (renderTime t)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
