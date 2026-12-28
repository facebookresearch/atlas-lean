/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.GeographyPSPACEComplete
import CSLibExt.Computability.Complexity.SpaceInclusions
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests for the PSPACE-completeness of Geography

The first group evaluates the decision problem on small graphs: a graph on which the first player
wins, one on which the first player loses, one on which the outcome depends on the rule that no
vertex is visited twice, and an instance with an edge that leaves the vertex set. The second group
derives corollaries from the two halves of the theorem: an exponential time bound for Geography, a
collapse if Geography is easy, and the transfer of hardness along reductions.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.GeographyPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

/-- The value of the decision problem on an encoded instance. -/
private theorem dec_encode (n : ℕ) (E : List (ℕ × ℕ)) (s : ℕ) :
    geographyDec (bitEncode (n, E, s)) = true ↔
      s < n ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧ GeoWins (n + 1) E s [s] := by
  unfold geographyDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]

/-- On the path `0 → 1` the first player moves to `1` and the second player is stuck. -/
example : geographyDec (bitEncode (2, [(0, 1)], 0)) = true := by
  rw [dec_encode]
  simp [GeoWins]

/-- On the path `0 → 1 → 2` the first player must move to `1` and then loses. -/
example : geographyDec (bitEncode (3, [(0, 1), (1, 2)], 0)) = false := by
  rw [← Bool.not_eq_true, dec_encode]
  simp [GeoWins]

/-- With the extra edge `0 → 2` the first player has a second move, which wins. -/
example : geographyDec (bitEncode (3, [(0, 1), (1, 2), (0, 2)], 0)) = true := by
  rw [dec_encode]
  simp [GeoWins]

/-- On the cycle `0 → 1 → 0` the second player may not return to the start, and so loses. -/
example : geographyDec (bitEncode (2, [(0, 1), (1, 0)], 0)) = true := by
  rw [dec_encode]
  simp [GeoWins]

/-- An edge that leaves the vertex set makes the instance invalid. -/
example : geographyDec (bitEncode (2, [(0, 1), (1, 5)], 0)) = false := by
  rw [← Bool.not_eq_true, dec_encode]
  simp

/-- The machine of the membership half decides Geography within an exponential time bound. -/
example : geographyDec ∈ EXP :=
  MetaMathlibExt.Complexity.KeyTheorems.PSPACESubsetEXP.pspace_subset_exp
    geography_pspace_complete.1

/-- If Geography is decidable in polynomial time, then so is every problem in `PSPACE`. -/
example (h : IsPolyTime geographyDec) {L : DecisionProblem} (hL : L ∈ PSPACE) : IsPolyTime L := by
  obtain ⟨f, hf, hfL⟩ := geography_pspace_complete.2 L hL
  have e : L = fun x => geographyDec (f x) := funext hfL
  rw [e]
  exact hf.comp h

/-- If Geography reduces to a problem `B`, then every problem in `PSPACE` reduces to `B`. -/
example {B : DecisionProblem} (h : Cslib.CookLevin.PolyManyOneRed geographyDec B)
    {L : DecisionProblem} (hL : L ∈ PSPACE) : Cslib.CookLevin.PolyManyOneRed L B := by
  obtain ⟨f, hf, hfL⟩ := geography_pspace_complete.2 L hL
  obtain ⟨g, hg, hgB⟩ := h
  exact ⟨fun x => g (f x), hf.comp hg, fun x => (hfL x).trans (hgB (f x))⟩

end CSLibExtTest.Complexity.KeyTheorems.GeographyPSPACEComplete
