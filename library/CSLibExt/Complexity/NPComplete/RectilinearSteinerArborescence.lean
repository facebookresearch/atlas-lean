/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescenceDefs
import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Bridge
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-!
# RECTILINEAR STEINER ARBORESCENCE is NP-complete

For membership, move vertices onto terminal grid lines without increasing the length,
then certify a tree by its directed grid edges. For hardness, encode a dense SAT instance
by a rectangular sheet of gates. The cost bound on each gate includes the signed costs
of its ports. These cancel on shared edges, so attaining the global bound forces a
consistent labeling. Doubling the grid coordinates keeps the total budget integral.

Source:
W. Shi and C. Su, "The rectilinear Steiner arborescence problem is NP-complete", SIAM Journal on
Computing 35 (2006), 729-740, doi:10.1137/S0097539704371353.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT

private theorem doubled_iff (B : ℕ) (P : List (ℕ × ℕ)) (k : ℕ)
    (hb : ∀ p ∈ P, p.1 ≤ B ∧ p.2 ≤ B) :
    RectilinearSteinerArborescenceFeasible (doubled P k) ↔ Occupied B P k := by
  have hz : 0 ∈ evenAxis B := mem_evenAxis.mpr ⟨0, Nat.zero_le _, rfl⟩
  refine (grid_iff _ _ _ hz hz ?_).trans (doubled_grid_iff B P k)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨mem_evenAxis.mpr ⟨_, (hb q hq).1, rfl⟩, mem_evenAxis.mpr ⟨_, (hb q hq).2, rfl⟩⟩

open Logic Layout Diagram DominatingSetPartialGrid.PadDense
open RectilinearTravelingSalesman.Emit (header poly_header)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem emit_iff (q : Emit.Key) (hr : Rect (Emit.cols q) q.2) :
    Accepts (Emit.cols q) q.2 ↔
      rectilinearSteinerArborescenceDec (bitEncode (Emit.select q)) = true := by
  rw [rectilinearSteinerArborescenceDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  by_cases ha : Aligned q.2
  · rw [Emit.select, ite_eq_left ((Emit.check_iff hr).mpr ha), Emit.output_eq]
    have hd : Placed (Emit.side q) (Emit.plan q) := placed hr ha
    have hw : WellFormed (doubled (terminals (Emit.side q) (Emit.plan q))
        (budget (Emit.side q) (Emit.plan q))) := hd.positive
    rw [and_iff_right hw, doubled_iff _ _ _ hd.bound]
    exact implementation hr ha
  · rw [Emit.select, ite_eq_right (mt (Emit.check_iff hr).mp ha)]
    constructor
    · intro hs
      obtain ⟨p, hp, hm⟩ := (matches_iff hr).mp hs
      exact (ha (aligned hp hm)).elim
    · exact fun h => (Nat.lt_irrefl 0 h.1).elim

private theorem fromDense :
    Cslib.CookLevin.PolyManyOneRed denseSatDec rectilinearSteinerArborescenceDec := by
  obtain ⟨T, hT⟩ := blocks
  let make : Word → Emit.Key := fun v => (header true v, render T v)
  have hh : PolyRaw (header true) := PolyRaw.of_bits (poly_header true)
  have hm : PolyRaw make := hh.pair (renderRaw T)
  have hf := (isPolyTime_padDense.comp (hm.comp Emit.selectRaw).isPolyTime).comp polyEncode
  refine ⟨_, hf, fun x => Bool.eq_iff_iff.mpr ?_⟩
  exact (render_correct hT x).trans (emit_iff (make (padDense x)) (render_width hT _))

/-- **RECTILINEAR STEINER ARBORESCENCE is NP-complete.** Source: Shi and Su (2006). -/
public theorem rectilinearSteinerArborescence_npComplete :
    rectilinearSteinerArborescenceDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rectilinearSteinerArborescenceDec :=
  ⟨Witness.membership, fun L hL =>
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL).trans fromDense⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
