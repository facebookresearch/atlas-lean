/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesDefs

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RectangularSpiralGalaxiesInstance) :
    rectangularSpiralGalaxiesDec (bitEncode i) = true ↔ WellFormed i ∧ RectangularSpiralGalaxiesFeasible i := by
  simp [rectangularSpiralGalaxiesDec, bitDecode_bitEncode]

open SpiralGalaxies (IsSolution centres rows cols)

/-- A one-cell board with its centre in the middle of the cell. -/
private abbrev one : RectangularSpiralGalaxiesInstance :=
  [[false, false, false], [false, true, false], [false, false, false]]

/-- The single cell is its own galaxy. -/
private theorem one_solution : IsSolution one fun _ => ⟨0, by decide⟩ := by
  intro j
  have hs : Subsingleton (Fin (centres one).length) := inferInstanceAs (Subsingleton (Fin 1))
  have hj : j = ⟨0, by decide⟩ := Subsingleton.elim _ _
  subst hj
  refine ⟨by decide, by decide, ?_⟩
  have : Nonempty {p : Fin (rows one) × Fin (cols one) |
      (fun _ => (⟨0, by decide⟩ : Fin (centres one).length)) p = ⟨0, by decide⟩} :=
    ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
  exact ⟨fun a b => by
    have : a = b := by
      apply Subtype.ext
      have h1 : Subsingleton (Fin (rows one) × Fin (cols one)) :=
        inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
      exact Subsingleton.elim _ _
    rw [this]⟩

/-- The galaxy of a one-cell board is the rectangle of rows `[0, 1)` and columns `[0, 1)`. -/
example : rectangularSpiralGalaxiesDec (bitEncode one) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed SpiralGalaxies.WellFormed; decide, _, one_solution,
    fun j => ?_⟩
  have hs : Subsingleton (Fin (centres one).length) := inferInstanceAs (Subsingleton (Fin 1))
  obtain rfl : j = ⟨0, by decide⟩ := Subsingleton.elim _ _
  exact ⟨0, 1, 0, 1, by decide⟩

/-- A one-cell board without a centre has no galaxy to put its cell in. -/
example :
    WellFormed [[false, false, false], [false, false, false], [false, false, false]] ∧
      rectangularSpiralGalaxiesDec
        (bitEncode ([[false, false, false], [false, false, false], [false, false, false]] :
          RectangularSpiralGalaxiesInstance)) = false := by
  have hf : ¬ RectangularSpiralGalaxiesFeasible
      [[false, false, false], [false, false, false], [false, false, false]] := by
    rintro ⟨g, -⟩
    exact (g (⟨0, by decide⟩, ⟨0, by decide⟩)).elim0
  exact ⟨by unfold WellFormed SpiralGalaxies.WellFormed; decide,
    by simp [rectangularSpiralGalaxiesDec, bitDecode_bitEncode, hf]⟩

/-- A single row is malformed; it has no cell, so it is vacuously solved by rectangles. -/
example :
    RectangularSpiralGalaxiesFeasible [[false]] ∧
      rectangularSpiralGalaxiesDec (bitEncode ([[false]] : RectangularSpiralGalaxiesInstance)) =
        false := by
  have hw : ¬ WellFormed [[false]] := by unfold WellFormed SpiralGalaxies.WellFormed; decide
  exact ⟨⟨fun p => p.1.elim0, fun j => j.elim0, fun j => j.elim0⟩,
    by simp [rectangularSpiralGalaxiesDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectangularSpiralGalaxiesDec [true] = false := by
  have h : bitDecode (α := RectangularSpiralGalaxiesInstance) [true] = none := rfl
  simp [rectangularSpiralGalaxiesDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
