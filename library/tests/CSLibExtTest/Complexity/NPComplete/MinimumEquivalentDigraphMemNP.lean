/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import Mathlib.Tactic.IntervalCases

/-!
# MINIMUM EQUIVALENT DIGRAPH NP membership tests

The tests decide a directed triangle with a redundant chord, which a bound of three arcs admits once
the chord is dropped, and an instance with a repeated arc, which is malformed, and they extract the
verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumEquivalentDigraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph

-- A path given by its vertex list, with its conditions in decidable form.
private theorem reachable_of_path {n : ℕ} {E : List (ℕ × ℕ)} {u v : ℕ} (path : List ℕ)
    (h : path.length ≤ n + 1 ∧ path ≠ [] ∧ path.getD 0 0 = u ∧
      path.getD (path.length - 1) 0 = v ∧
      ∀ j < path.length - 1, DAdj E (path.getD j 0) (path.getD (j + 1) 0) = true) :
    Reachable n E u v :=
  ⟨path, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j hj => h.2.2.2.2 j (by omega)⟩

-- The walk around the triangle `0 → 1 → 2 → 0` from `u` to `v`.
private def around (u v : ℕ) : List ℕ :=
  (List.range ((v + 3 - u) % 3 + 1)).map fun k => (u + k) % 3

-- Along the triangle, and along the triangle with the chord `0 → 2`, every vertex reaches every
-- vertex.
private theorem reachable_around {u v : ℕ} (hu : u < 3) (hv : v < 3) :
    Reachable 3 [(0, 1), (1, 2), (2, 0)] u v ∧
      Reachable 3 [(0, 1), (1, 2), (2, 0), (0, 2)] u v := by
  refine ⟨reachable_of_path (around u v) ?_, reachable_of_path (around u v) ?_⟩ <;>
    interval_cases u <;> interval_cases v <;> decide

-- The triangle with the chord, and a bound of three arcs.
private def triangleChord : MinimumEquivalentDigraphInstance :=
  (3, [(0, 1), (1, 2), (2, 0), (0, 2)], 3)

private theorem triangleChord_accepted :
    minimumEquivalentDigraphDec (bitEncode triangleChord) = true := by
  classical
  simp only [minimumEquivalentDigraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold triangleChord WellFormed; decide, [(0, 1), (1, 2), (2, 0)], by decide,
    by decide, fun u hu v hv => ?_⟩
  exact ⟨fun _ => (reachable_around hu hv).1, fun _ => (reachable_around hu hv).2⟩

-- A repeated arc makes the instance malformed, whatever the bound.
private def repeated : MinimumEquivalentDigraphInstance := (2, [(0, 1), (0, 1)], 2)

private theorem repeated_rejected : minimumEquivalentDigraphDec (bitEncode repeated) = false := by
  classical
  have hw : ¬ WellFormed repeated := by
    unfold repeated WellFormed
    decide
  simp [minimumEquivalentDigraphDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangleChord).length ∧
      R (bitEncode triangleChord, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumEquivalentDigraph_mem_NP
  refine ⟨p, R, hR, (h _).mp triangleChord_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode repeated, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [repeated_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
