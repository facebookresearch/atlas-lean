/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.PolyLookup
public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Input
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Emitting the Tatamibari instance in polynomial time

Two bounded loops emit clues in row order. The output of the inner loop at a
marked cell is a delimited encoding of its triple, and at an unmarked cell it
is empty. The unary loop bounds are also written in binary as the dimensions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open ComplexityTheory BitstringEncoding Block
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem clues_encode (m n : ℕ) (mark : ℕ → ℕ → Bool) :
    bitEncode (puzzle m n mark).2.2 =
      (List.range m).flatMap fun r => (List.range n).flatMap fun c =>
        if mark r c then delimit (bitEncode (r, c, (1 : ℕ))) else [] := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, puzzle]
  dsimp only
  rw [List.flatMap_assoc, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r _
  induction List.range n with
  | nil => rfl
  | cons c cs ih => cases he : mark r c <;> simp [he, ih]

/-- Polynomial-time emission of horizontal clues by `polyFlatMapRange`. Both dimensions
must be polynomial-time unary counts. The mark test must run in polynomial time on a
framed unary column, then a framed unary row, then the original input. -/
theorem puzzle_poly {m n : List Bool → ℕ} (hm : PolyCount m) (hn : PolyCount n)
    (mark : List Bool → ℕ → ℕ → Bool)
    (hp : IsPolyTime fun s => mark (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) :
    IsPolyTime fun w => bitEncode (puzzle (m w) (n w) (mark w)) := by
  have hc : IsPolyTime fun w => bitEncode (puzzle (m w) (n w) (mark w)).2.2 := by
    simp only [clues_encode]
    apply polyFlatMapRange hm
    have hn' : PolyCount (fun w => n (afterFrame w)) := polyAfterFrame.comp hn
    apply polyFlatMapRange hn'
    have hr := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    have hk := PolyCount.length polyFirstFrame
    exact polyIte hp ((polyPack hr.binary
      (polyPack hk.binary (polyConst (bitEncode (1 : ℕ))))).comp polyDelimit) (polyConst [])
  exact polyPack hm.binary (polyPack hn.binary hc)

/-- Encode the enclosed board selected by the two unary fields and the matrix bits.
The empty input gives the board with no variables and no clauses. -/
def emit (s : List Bool) : List Bool :=
  let n := (firstFrame (frameMatrix s)).length
  let m := (firstFrame (afterFrame (frameMatrix s))).length
  bitEncode (board n (polarity n (matrixBit s)) m).enclosed

/-- The complete map from padded strings to canonically encoded grids is polynomial-time. -/
theorem emit_poly : IsPolyTime emit := by
  have hn := PolyCount.length (frameMatrix_poly.comp polyFirstFrame)
  have hm := PolyCount.length ((frameMatrix_poly.comp polyAfterFrame).comp polyFirstFrame)
  have hh := (PolyCount.const 1).add ((clauseHeight_poly hn).mul hm)
  have hw := ((PolyCount.const 64).mul (hn.add (.const 1))).add (.const 2)
  change IsPolyTime (fun w => emit w)
  simp only [emit, ← render_framedAt, render]
  apply puzzle_poly ((PolyCount.const 18).mul hh)
    (((PolyCount.const 26).mul hw).add (.const 1))
  have hs := polyAfterFrame.comp polyAfterFrame
  exact mark_poly (bit := fun w => matrixBit (afterFrame (afterFrame w)))
    (PolyCount.length (hs.comp (frameMatrix_poly.comp polyFirstFrame))) (matrixBit_poly hs)
    (PolyCount.length (polyAfterFrame.comp polyFirstFrame)) (PolyCount.length polyFirstFrame)

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
