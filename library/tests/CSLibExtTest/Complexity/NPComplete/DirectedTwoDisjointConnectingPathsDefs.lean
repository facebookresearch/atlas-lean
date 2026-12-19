/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedTwoDisjointConnectingPathsInstance) :
    directedTwoDisjointConnectingPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedTwoDisjointConnectingPathsFeasible i := by
  simp [directedTwoDisjointConnectingPathsDec, bitDecode_bitEncode]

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

/-- The start and the end of a directed path lie on it. -/
private theorem ends_mem {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ}
    (h : IsDirectedPath A s t p) : s ∈ p ∧ t ∈ p :=
  ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2.1⟩

/-- Arcs `0 → 1` and `2 → 3`, with the pairs `(0, 1)` and `(2, 3)`. -/
private abbrev twoArcs : DirectedTwoDisjointConnectingPathsInstance :=
  (4, [(0, 1), (2, 3)], 0, 1, 2, 3)

/-- `twoArcs` is well formed. -/
private theorem twoArcs_wellFormed : WellFormed twoArcs := by unfold WellFormed; decide

/-- The single arcs are the two paths. -/
private theorem twoArcs_feasible : DirectedTwoDisjointConnectingPathsFeasible twoArcs :=
  ⟨[0, 1], [2, 3], by unfold IsDirectedPath; decide, by unfold IsDirectedPath; decide,
    List.disjoint_left.mpr (by decide)⟩

/-- Every path from `0` to `1` and from `2` to `3` passes through the hub `4`. -/
private abbrev hub : DirectedTwoDisjointConnectingPathsInstance :=
  (5, [(0, 4), (4, 1), (2, 4), (4, 3)], 0, 1, 2, 3)

/-- `hub` is well formed. -/
private theorem hub_wellFormed : WellFormed hub := by unfold WellFormed; decide

/-- Both paths contain `4`, so they are not disjoint. -/
private theorem hub_infeasible : ¬ DirectedTwoDisjointConnectingPathsFeasible hub := by
  rintro ⟨p, q, hp, hq, hd⟩
  obtain ⟨b, hb, hbp⟩ := second hp (by decide)
  obtain ⟨c, hc, hcq⟩ := second hq (by decide)
  simp at hb hc
  subst hb hc
  exact hd hbp hcq

/-- Each path alone exists in `hub`: only disjointness fails. -/
example : IsDirectedPath hub.2.1 0 1 [0, 4, 1] ∧ IsDirectedPath hub.2.1 2 3 [2, 4, 3] := by
  unfold IsDirectedPath; decide

/-- A path follows the arcs in their direction: `[1, 0]` is not a path from `1` to `0`. -/
example : ¬ IsDirectedPath [(0, 1)] 1 0 [1, 0] := by unfold IsDirectedPath; decide

/-- The decision problem accepts the encoding of `twoArcs`. -/
example : directedTwoDisjointConnectingPathsDec (bitEncode twoArcs) = true := by
  simp [directedTwoDisjointConnectingPathsDec, bitDecode_bitEncode, twoArcs_wellFormed,
    twoArcs_feasible]

/-- It rejects the encoding of the well-formed instance `hub`. -/
example : directedTwoDisjointConnectingPathsDec (bitEncode hub) = false := by
  simp [directedTwoDisjointConnectingPathsDec, bitDecode_bitEncode, hub_infeasible]

/-- Malformed: the terminals `s₂ = t₂` coincide. The feasibility predicate alone accepts the
one-vertex path `[2]` beside `[0, 1]`. -/
example : DirectedTwoDisjointConnectingPathsFeasible (3, [(0, 1)], 0, 1, 2, 2) ∧
    ¬ WellFormed ((3, [(0, 1)], 0, 1, 2, 2) : DirectedTwoDisjointConnectingPathsInstance) :=
  ⟨⟨[0, 1], [2], by unfold IsDirectedPath; decide, by unfold IsDirectedPath; decide,
    List.disjoint_left.mpr (by decide)⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: a loop, a repeated arc and an arc out of range, each beside the two paths of
`twoArcs`. -/
example : ¬ WellFormed ((4, [(0, 1), (2, 3), (1, 1)], 0, 1, 2, 3) :
      DirectedTwoDisjointConnectingPathsInstance) ∧
    ¬ WellFormed ((4, [(0, 1), (2, 3), (0, 1)], 0, 1, 2, 3) :
      DirectedTwoDisjointConnectingPathsInstance) ∧
    ¬ WellFormed ((4, [(0, 1), (2, 3), (3, 7)], 0, 1, 2, 3) :
      DirectedTwoDisjointConnectingPathsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedTwoDisjointConnectingPathsDec [true] = false := by
  have h : bitDecode (α := DirectedTwoDisjointConnectingPathsInstance) [true] = none := rfl
  simp [directedTwoDisjointConnectingPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths
