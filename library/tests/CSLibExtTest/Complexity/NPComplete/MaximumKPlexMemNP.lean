/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumKPlexMemNP
import Mathlib.Tactic.FinCases

/-!
# MAXIMUM K-PLEX NP membership tests

The tests decide, for `k = 1`, an edge asking for two vertices (a yes-instance), two isolated
vertices asking for two vertices (a well-formed no-instance) and an edge listed in both
orientations (a malformed instance), and they extract the verifier that NP membership provides.
They also apply the membership for every `k` at `k = 0`, outside the hypothesis `1 ≤ k` of
`maximumKPlex_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumKPlexMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

-- The instances `edge` and `two`, and the proofs of `edge_accepted` and `two_rejected`, follow the
-- examples `edge_feasible` and `two_not_feasible` of the tests in
-- `CSLibExtTest.Complexity.NPComplete.MaximumKPlexDefs`.

-- The edge `0 - 1`, asking for two vertices.
private abbrev edge : MaximumKPlexInstance := (2, [(0, 1)], 2)

-- Two isolated vertices, asking for two vertices.
private abbrev two : MaximumKPlexInstance := (2, [], 2)

-- The edge `0 - 1` listed in both orientations, which makes the instance malformed.
private abbrev both : MaximumKPlexInstance := (2, [(0, 1), (1, 0)], 2)

-- With `k = 1` both ends of an edge form a 1-plex: each has the other as a neighbour.
private theorem edge_accepted : maximumKPlexDec 1 (bitEncode edge) = true := by
  classical
  simp only [maximumKPlexDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, Finset.univ, by simp, fun v _ => ?_⟩
  have : (Finset.univ.filter fun u => (Graph edge).Adj v u).Nonempty := by
    fin_cases v
    · exact ⟨1, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨0, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  exact le_trans (by simp) (Finset.card_pos.2 this)

-- With `k = 1` two isolated vertices are no 1-plex: vertex `0` has no neighbour.
private theorem two_rejected : maximumKPlexDec 1 (bitEncode two) = false := by
  classical
  simp only [maximumKPlexDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hplex⟩
  have hS2 : S = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hS)
  subst hS2
  have h := hplex 0 (Finset.mem_univ _)
  have : (Finset.univ.filter fun u => (Graph two).Adj 0 u) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun u _ => by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this] at h
  simp at h

-- An edge listed in both orientations is rejected, although its graph is the edge.
private theorem both_rejected : maximumKPlexDec 1 (bitEncode both) = false := by
  classical
  simp [maximumKPlexDec, bitDecode_bitEncode, WellFormed]

-- No certificate within the bound passes the verifier on a no-instance.
private theorem rejects_all {R : List Bool × List Bool → Bool} {p : Polynomial ℕ} {x : List Bool}
    (h : ∀ x, maximumKPlexDec 1 x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (hx : maximumKPlexDec 1 x = false) (w : List Bool) (hw : w.length ≤ p.eval x.length) :
    R (x, w) = false := by
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hx] at ha
    contradiction

-- The verifier that NP membership provides accepts a certificate of the edge within the bound,
-- and rejects every certificate within the bound of the two no-instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edge).length ∧
      R (bitEncode edge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode two).length →
      R (bitEncode two, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode both).length →
      R (bitEncode both, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumKPlex_mem_NP 1 le_rfl
  exact ⟨p, R, hR, (h _).mp edge_accepted, rejects_all h two_rejected,
    rejects_all h both_rejected⟩

-- The membership for every `k` also covers `k = 0`, outside the hypothesis `1 ≤ k`.
example : maximumKPlexDec 0 ∈ Cslib.Complexity.NP := maximumKPlexDec_mem_NP 0

end CSLibExtTest.Complexity.NPComplete.MaximumKPlexMemNP
