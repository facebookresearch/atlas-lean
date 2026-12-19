/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FixedVertexDirectedSubgraphHomeomorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.FixedVertexDirectedSubgraphHomeomorphism

open MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (k : ℕ) (AH : List (ℕ × ℕ)) (i : FixedVertexDirectedSubgraphHomeomorphismInstance) :
    fixedVertexDirectedSubgraphHomeomorphismDec k AH (bitEncode i) = true ↔
      WellFormed k i ∧ FixedVertexDirectedSubgraphHomeomorphismFeasible AH i := by
  simp [fixedVertexDirectedSubgraphHomeomorphismDec, bitDecode_bitEncode]

/-- A directed path between distinct vertices leaves its start along an arc to a vertex on it. -/
private theorem second {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ}
    (h : IsDirectedPath A s t p) (hst : s ≠ t) : ∃ b, (s, b) ∈ A ∧ b ∈ p := by
  obtain ⟨hh, hl, -, hc⟩ := h
  rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hh
  · simp at hh hl
    exact absurd (hh.symm.trans hl) hst
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨b, (List.isChain_cons_cons.mp hc).1, by simp⟩

/-- Vertices `0, 1` with the arc list `A` and the images `m 0 = 0`, `m 1 = 1`. -/
private abbrev two (A : List (ℕ × ℕ)) : FixedVertexDirectedSubgraphHomeomorphismInstance :=
  (2, A, [0, 1])

/-- The arc `0 → 1` of `G` serves the pattern arc `0 → 1`. -/
private theorem arc_feasible :
    FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (two [(0, 1)]) :=
  ⟨[[0, 1]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil, List.pairwise_singleton _ _⟩

/-- Without arcs no path leaves `m 0 = 0`. -/
private theorem empty_infeasible :
    ¬ FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (two []) := by
  rintro ⟨paths, hF, -⟩
  cases hF with
  | cons h _ =>
    obtain ⟨b, hb, -⟩ := second h.1 (by decide)
    simp at hb

/-- The decision problem for the pattern `0 → 1` accepts the encoding of `two [(0, 1)]`. -/
example : fixedVertexDirectedSubgraphHomeomorphismDec 2 [(0, 1)] (bitEncode (two [(0, 1)])) =
    true := by
  have hw : WellFormed 2 (two [(0, 1)]) := by unfold WellFormed; decide
  simp [fixedVertexDirectedSubgraphHomeomorphismDec, bitDecode_bitEncode, hw, arc_feasible]

/-- It rejects the encoding of the well-formed instance `two []`. -/
example : WellFormed 2 (two []) ∧
    fixedVertexDirectedSubgraphHomeomorphismDec 2 [(0, 1)] (bitEncode (two [])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [fixedVertexDirectedSubgraphHomeomorphismDec, bitDecode_bitEncode, empty_infeasible]

/-- A path may pass only unprescribed vertices: `0 → 2 → 1` serves `0 → 1`, while `0 → 1 → 2`
cannot serve `0 → 2` with `m = [0, 2, 1]`, since it passes the prescribed `1`. -/
example : FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (3, [(0, 2), (2, 1)], [0, 1]) ∧
    ¬ FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (3, [(0, 1), (1, 2)], [0, 2,
        1]) := by
  refine ⟨⟨[[0, 2, 1]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil,
    List.pairwise_singleton _ _⟩, ?_⟩
  rintro ⟨paths, hF, -⟩
  cases hF with
  | cons h _ =>
    obtain ⟨b, hb, hbp⟩ := second h.1 (by decide)
    simp at hb
    subst hb
    have := h.2 1 hbp (by simp)
    simp at this

/-- The pattern is not validated: the loop `0 → 0` of the pattern is served by the one-vertex
path `[0]`, so the decision problem for `k = 1` accepts. -/
example : ¬ PatternWellFormed 1 [(0, 0)] ∧
    fixedVertexDirectedSubgraphHomeomorphismDec 1 [(0, 0)]
      (bitEncode ((1, [], [0]) : FixedVertexDirectedSubgraphHomeomorphismInstance)) = true := by
  have hw : WellFormed 1 ((1, [], [0]) : FixedVertexDirectedSubgraphHomeomorphismInstance) := by
    unfold WellFormed; decide
  have hf : FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 0)] (1, [], [0]) :=
    ⟨[[0]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil, List.pairwise_singleton _ _⟩
  exact ⟨by unfold PatternWellFormed; decide,
    by simp [fixedVertexDirectedSubgraphHomeomorphismDec, bitDecode_bitEncode, hw, hf]⟩

/-- One arc serves both copies of a repeated pattern arc, since the two paths share only the
prescribed `0` and `1`. -/
example : FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1), (0, 1)] (two [(0, 1)]) :=
  ⟨[[0, 1], [0, 1]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩
    (.cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil), by decide⟩

/-- The vertex count is not read: with `n = 0` the arc still serves the pattern, and only
`WellFormed` rejects the instance. -/
example : FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (0, [(0, 1)], [0, 1]) ∧
    ¬ WellFormed 2 ((0, [(0, 1)], [0, 1]) : FixedVertexDirectedSubgraphHomeomorphismInstance) :=
  ⟨⟨[[0, 1]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil,
    List.pairwise_singleton _ _⟩, by unfold WellFormed; decide⟩

/-- Malformed: the image list `[0]` is too short. The missing image reads as `0`, so the
one-vertex path `[0]` serves `0 → 1` and the feasibility predicate alone accepts it. -/
example : FixedVertexDirectedSubgraphHomeomorphismFeasible [(0, 1)] (2, [(0, 1)], [0]) ∧
    ¬ WellFormed 2 ((2, [(0, 1)], [0]) : FixedVertexDirectedSubgraphHomeomorphismInstance) :=
  ⟨⟨[[0]], .cons ⟨by unfold IsDirectedPath; decide, by decide⟩ .nil,
    List.pairwise_singleton _ _⟩, by unfold WellFormed; decide⟩

/-- Malformed: repeated images. -/
example : ¬ WellFormed 2 ((2, [(0, 1)], [0, 0]) :
    FixedVertexDirectedSubgraphHomeomorphismInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : fixedVertexDirectedSubgraphHomeomorphismDec 2 [(0, 1)] [true] = false := by
  have h : bitDecode (α := FixedVertexDirectedSubgraphHomeomorphismInstance) [true] = none := rfl
  simp [fixedVertexDirectedSubgraphHomeomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.FixedVertexDirectedSubgraphHomeomorphism
