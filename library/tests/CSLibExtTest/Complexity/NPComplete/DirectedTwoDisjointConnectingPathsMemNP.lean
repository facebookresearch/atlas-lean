/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP

/-!
# DIRECTED DISJOINT CONNECTING PATHS with `k = 2` NP membership tests

The tests decide two instances on seven and six vertices. In the ladder, the rails
`0 → 1 → 2 → 3` and `4 → 5 → 6`, joined by the rung `1 → 5`, connect `0` to `3` and `4` to `6`
by vertex-disjoint paths. In the bridge, the only arcs out of `0` and out of `1` both enter `2`,
so every path from `0` to `4` and every path from `1` to `5` meet at `2`. One polynomial-time
verifier that NP membership provides then has an accepted short certificate for the ladder and
none for the bridge.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

-- Two rails joined by a rung.
private def ladder : DirectedTwoDisjointConnectingPathsInstance :=
  (7, [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (1, 5)], 0, 3, 4, 6)

private theorem ladder_accepted :
    directedTwoDisjointConnectingPathsDec (bitEncode ladder) = true := by
  simp only [directedTwoDisjointConnectingPathsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold ladder WellFormed; decide, [0, 1, 2, 3], [4, 5, 6], ?_, ?_,
    List.disjoint_left.mpr (by decide)⟩ <;>
    · unfold ladder IsDirectedPath
      decide

-- Both connections must cross the vertex `2`.
private def bridge : DirectedTwoDisjointConnectingPathsInstance :=
  (6, [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)], 0, 4, 1, 5)

-- A path between distinct vertices leaves its start along an arc.
private theorem leaves_along_arc {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ} (hst : s ≠ t)
    (h : IsDirectedPath A s t p) : ∃ v rest, p = s :: v :: rest ∧ (s, v) ∈ A := by
  obtain ⟨hs, ht, -, hc⟩ := h
  match p, hs, ht, hc with
  | [a], hs, ht, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hs ht
    exact absurd (hs.symm.trans ht) hst
  | a :: v :: rest, hs, _, hc =>
    obtain rfl : a = s := by simpa using hs
    exact ⟨v, rest, rfl, (List.isChain_cons_cons.mp hc).1⟩

private theorem bridge_rejected :
    directedTwoDisjointConnectingPathsDec (bitEncode bridge) = false := by
  have hf : ¬ DirectedTwoDisjointConnectingPathsFeasible bridge := by
    rintro ⟨p, q, hp, hq, hpq⟩
    obtain ⟨v, r, rfl, hv⟩ := leaves_along_arc (by decide) hp
    obtain ⟨w, r', rfl, hw⟩ := leaves_along_arc (by decide) hq
    simp [bridge] at hv hw
    subst hv hw
    exact hpq (a := 2) (by simp) (by simp)
  simp [directedTwoDisjointConnectingPathsDec, hf]

-- One verifier from NP membership answers both test instances correctly through its short
-- certificates.
example : ∃ (P : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ e ∈ [(ladder, true), (bridge, false)],
        (∃ w : List Bool, w.length ≤ P.eval (bitEncode e.1).length ∧
          R (bitEncode e.1, w) = true) ↔ e.2 = true := by
  obtain ⟨P, R, hR, h⟩ := directedTwoDisjointConnectingPaths_mem_NP
  refine ⟨P, R, hR, fun e he => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp [ladder_accepted]
  · simp [bridge_rejected]

end CSLibExtTest.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
