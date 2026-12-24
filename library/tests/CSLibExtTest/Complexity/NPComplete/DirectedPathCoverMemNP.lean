/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedPathCoverMemNP

/-!
# DIRECTED PATH COVER NP membership tests

The tests decide a digraph covered by two paths, a digraph with a thousand vertices and no arcs,
whose cover has a thousand one-vertex paths, and an instance with a repeated arc, and they extract
the verifier that NP membership provides: it accepts a short certificate for the thousand vertices
and one for the two paths, and rejects every short certificate for the repeated arc.

The proof for the two paths follows the feasibility test of
`CSLibExtTest.Complexity.NPComplete.DirectedPathCoverDefs`, and the test of the extracted verifier
is adapted from that of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedPathCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

-- Five vertices with the arcs `0 → 1`, `1 → 2` and `3 → 4`, covered by the paths `[0, 1, 2]` and
-- `[3, 4]`.
private abbrev twoPaths : DirectedPathCoverInstance := (5, [(0, 1), (1, 2), (3, 4)], 2)

private theorem twoPaths_accepted : directedPathCoverDec (bitEncode twoPaths) = true := by
  simp only [directedPathCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [[0, 1, 2], [3, 4]], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> refine ⟨by decide, by decide, fun j hj => ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
    all_goals decide
  · obtain rfl : j = 0 := by simp at hj; omega
    decide

-- A thousand vertices and no arcs: a thousand one-vertex paths, and the bound a thousand.
private abbrev manyIsolated : DirectedPathCoverInstance := (1000, [], 1000)

private theorem manyIsolated_accepted : directedPathCoverDec (bitEncode manyIsolated) = true := by
  simp only [directedPathCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], (List.range 1000).map fun v => [v], by simp, fun p hp => ?_,
    fun v hv => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    refine ⟨List.nodup_singleton v, fun u hu => ?_, fun j hj => by simp at hj⟩
    rw [List.mem_singleton] at hu
    exact hu ▸ List.mem_range.1 hv
  · refine ⟨[v], List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩, List.mem_singleton_self v,
      fun p' hp' hvp' => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp'
    rw [List.mem_singleton] at hvp'
    rw [hvp']

-- A repeated arc makes the instance malformed.
private abbrev dupArc : DirectedPathCoverInstance := (3, [(1, 2), (0, 1), (1, 2)], 1)

private theorem dupArc_rejected : directedPathCoverDec (bitEncode dupArc) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [directedPathCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨⟨h, -⟩, -⟩
  exact absurd h (by decide)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode manyIsolated).length ∧
      R (bitEncode manyIsolated, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoPaths).length ∧
      R (bitEncode twoPaths, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode dupArc).length →
      R (bitEncode dupArc, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := directedPathCover_mem_NP
  refine ⟨p, R, hR, (h _).mp manyIsolated_accepted, (h _).mp twoPaths_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode dupArc, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [dupArc_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DirectedPathCoverMemNP
