/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesMemNP

/-!
# RECTANGULAR SPIRAL GALAXIES NP membership tests

The tests decide a board of one row of two cells with its centre on the edge between them
(accepted: the whole board is one rectangle), the same board with its centre in the left cell
(rejected: the right cell would have to go to the only centre, and its reflection about that centre
lies off the board), and a lattice with an even number of rows (malformed), and they extract the
verifier that NP membership provides and read it on the first two boards. The last test is adapted
from the last test of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.RectangularSpiralGalaxiesMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
open MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies (IsSolution centres rows cols)

-- One row of two cells, with its centre on the edge between them.
private abbrev domino : RectangularSpiralGalaxiesInstance :=
  [[false, false, false, false, false], [false, false, true, false, false],
    [false, false, false, false, false]]

-- The same board, with its centre in the left cell.
private abbrev lopsided : RectangularSpiralGalaxiesInstance :=
  [[false, false, false, false, false], [false, true, false, false, false],
    [false, false, false, false, false]]

private theorem domino_accepted : rectangularSpiralGalaxiesDec (bitEncode domino) = true := by
  let g : Fin (rows domino) × Fin (cols domino) → Fin (centres domino).length :=
    fun _ => ⟨0, by decide⟩
  have : Subsingleton (Fin (centres domino).length) := inferInstanceAs (Subsingleton (Fin 1))
  have hj : ∀ j : Fin (centres domino).length, j = ⟨0, by decide⟩ := fun j =>
    Subsingleton.elim _ _
  have hsol : IsSolution domino g := by
    intro j
    obtain rfl := hj j
    refine ⟨fun _ _ _ _ _ => rfl, by decide, ?_⟩
    have hset : {p : Fin (rows domino) × Fin (cols domino) | g p = ⟨0, by decide⟩} =
        Set.univ := Set.eq_univ_of_forall fun _ => rfl
    rw [hset]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr
      (SimpleGraph.Connected.boxProd (SimpleGraph.connected_pathGraph_add_one 0)
        (SimpleGraph.connected_pathGraph_add_one 1))
  simp only [rectangularSpiralGalaxiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.WellFormed
    decide, g, hsol, fun j => ?_⟩
  obtain rfl := hj j
  exact ⟨0, 1, 0, 2, by decide⟩

private theorem lopsided_rejected : rectangularSpiralGalaxiesDec (bitEncode lopsided) = false := by
  simp only [rectangularSpiralGalaxiesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, g, hsol, -⟩
  -- the right cell goes to the only centre, whose reflection of it lies left of the board
  let p : Fin (rows lopsided) × Fin (cols lopsided) := (⟨0, by decide⟩, ⟨1, by decide⟩)
  obtain ⟨q, -, -, hq⟩ := (hsol (g p)).2.1 p rfl
  have hc : ∀ j : Fin (centres lopsided).length, ((centres lopsided).get j).2 = 1 := by decide
  rw [hc] at hq
  change (q.2 : ℕ) + 1 + 1 = 1 at hq
  omega

-- A lattice with an even number of rows has no board.
example : rectangularSpiralGalaxiesDec
    (bitEncode ([[false, false, false], [false, true, false], [false, false, false],
      [false, false, false]] : RectangularSpiralGalaxiesInstance)) = false := by
  simp [rectangularSpiralGalaxiesDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode domino).length ∧
      R (bitEncode domino, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode lopsided).length →
      R (bitEncode lopsided, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := rectangularSpiralGalaxies_mem_NP
  refine ⟨p, R, hR, (h _).mp domino_accepted, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  have h₁ := (h _).mpr ⟨w, hw, hr⟩
  rw [lopsided_rejected] at h₁
  exact Bool.false_ne_true h₁

end CSLibExtTest.Complexity.NPComplete.RectangularSpiralGalaxiesMemNP
