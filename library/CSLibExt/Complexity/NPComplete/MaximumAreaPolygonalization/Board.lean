/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Geometric
public import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface2
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface3

/-!
# Correctness of the table

For a positive rectangle the emitted instance is well formed. The
anchor frame and the area charges contract a feasible polygon to a
spanning path. Conversely the geometry of the opened wiring lets
us expand a spanning path into strips. Finally the incidence labels
identify the spanning path problem with the cell constraints.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Boundary Wires MinimumAreaPolygonalization

/-- At positive height and width, the emitted instance is well formed
and meets its area threshold exactly when the rectangle is solvable. -/
theorem correct (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (b : List Bool) :
    let i := instanceOf (draw table m k b)
    WellFormed i ∧ (MaximumAreaPolygonalizationFeasible i ↔ CubicTile.GridSat m k b) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  have hb := board m k b
  have he := gaps _ hb.large
  obtain ⟨g, lab, mate, δ, hg, hr, hf, hc, hgen, hp, hn, h₂⟩ := hb.framed he
  refine ⟨hf.valid, (hf.iff_spans hc hgen hp hn h₂ ?_).trans ?_⟩
  · rw [hr]
    intro h
    have hA : g.A = ((0 : ℝ), (rise (draw table m k b) : ℝ)) := by
      rw [Anchors.A, hg]
    rw [hA]
    exact hb.strips he (hb.small he) clear (fun i a c h => (at_corner i a c h).1)
      (second_terminal m k b) (fun i a c h => (at_corner i a c h).2) h
  · rw [hr]
    exact (Schedule.labels (m := m) b hk).spans_iff hk
      (Lanes.Cable.bundles (baseX m k, 1702500) (network m k b))
      (openingAt m k b) (opening b _).toOpenAt

private theorem encode_iff (i : MinimumAreaPolygonalizationInstance) (h : WellFormed i) :
    maximumAreaPolygonalizationDec (BitstringEncoding.bitEncode i) ↔
      MaximumAreaPolygonalizationFeasible i := by
  simp only [maximumAreaPolygonalizationDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, h, true_and]

/-- Decoding the emitted bitstring preserves the cell decision for
all masks in positive dimensions. -/
theorem emit_iff (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (b : List Bool) :
    maximumAreaPolygonalizationDec (emit table m k b) ↔ CubicTile.GridSat m k b := by
  have hi := correct m k hm hk b
  exact (encode_iff (instanceOf (draw table m k b)) hi.1).trans hi.2

open Cslib.Complexity Cslib.Complexity.DenseSAT

/-- A polynomial reduction on all dense input words, including the
case in which the decoded clause list is empty. -/
theorem dense : PolyManyOneRed denseSatDec maximumAreaPolygonalizationDec := by
  obtain ⟨f, hf, ht⟩ := transduction table
  refine ⟨f, hf, ?_⟩
  intro w
  obtain ⟨m, k, b, hm, hk, he, hl, hs⟩ := Cells.of_word w
  rw [ht w m k b hm hk he hl, Bool.eq_iff_iff, emit_iff m k hm hk, hs]
  simp [denseSatDec]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
