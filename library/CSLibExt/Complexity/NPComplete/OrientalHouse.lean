/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OrientalHouseDefs
import CSLibExt.Complexity.NPComplete.OrientalHouse.PanelTransfer
import CSLibExt.Complexity.NPComplete.OrientalHouse.Partition
import CSLibExt.Complexity.NPComplete.OrientalHouse.Physical
import CSLibExt.Complexity.NPComplete.OrientalHouse.Readout
import CSLibExt.Complexity.NPComplete.OrientalHouse.Verify
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-!
# ORIENTAL HOUSE is NP-complete

The certificate lists the cells in order. For hardness, a fixed table prints a rectangular
array of crossings. Each crossing passes a variable down its column and updates the truth
value of a clause along its row. The two settings of each switch encode the choices of a
Boolean circuit. A single path through the printed cells exists exactly when those choices
satisfy the circuit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Cslib.Complexity.DenseSAT

private theorem realization : ∃ T : Stencil, ∀ m n, 0 < m → 0 < n → ∀ bits,
    (WellFormed (T.board m n bits) ∧ OrientalHouseFeasible (T.board m n bits)) ↔
      Logic.ArraySat m n bits := by
  classical
  obtain ⟨pre, hp⟩ := InkTransfer.core_pre
  refine ⟨(Stamp.sheet (paint pre)).matrix.stencil, fun m n hm hn bits => ?_⟩
  let P : Plan := ⟨m, n, bits, hm, hn⟩
  obtain ⟨edge, filled⟩ := P.fill
  let B := P.mat (P.full edge)
  let mk := P.mark (P.full edge)
  obtain ⟨forest, rooted, ⟨labels⟩⟩ := P.labels edge filled
  obtain ⟨z, free, last, start, ink⟩ := RotatedInk.transfer P (P.full edge) pre hp
    (P.inkAt pre) (P.keeps_core edge filled.good) (P.white_read pre edge filled)
  have charts := P.rectangles (P.full edge) (paint pre) (P.inkAt pre) (P.marked_rows pre)
  obtain ⟨E, hs, hm', hz, white, spoke⟩ := MountTransfer.assemble P.drawing.circuit.expand.net
    (Stamp.board (paint pre) P) B mk z (P.inkAt pre) forest rooted labels free
    (congrArg Stamp.rc start) (congrArg Stamp.rc last) (P.read_at pre) (P.plain pre) charts
  have route := InkTransfer.routing _ _ B mk z _ E hs hm' hz white spoke (P.read_at pre) ink
  exact (Stamp.sheet (paint pre)).correct hm hn bits P.patches E route (PanelTransfer.transfer P)

private theorem reduction : Cslib.CookLevin.PolyManyOneRed denseSatDec orientalHouseDec := by
  obtain ⟨T, h⟩ := realization
  exact T.reduction h

/-- **ORIENTAL HOUSE is NP-complete.** Source: Tang (2020), Section 3.4. -/
public theorem orientalHouse_npComplete :
    orientalHouseDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L orientalHouseDec :=
  ⟨mem_NP, fun L h => (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L h).trans
    reduction⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
