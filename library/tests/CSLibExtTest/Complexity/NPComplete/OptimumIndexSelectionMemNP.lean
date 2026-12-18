/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OptimumIndexSelectionMemNP

/-!
# OPTIMUM INDEX SELECTION NP membership tests

The tests decide three records on two attributes that need both attributes, accepted with bound
`2` and rejected with bound `1`, and an instance without records, which the empty set of
attributes indexes whatever the number of attributes, and they extract the verifier that NP
membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.OptimumIndexSelectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

-- Records `(0, 0)`, `(0, 1)` and `(1, 0)`: only attribute `1` tells the first two apart, and only
-- attribute `0` the first and the third.
private def three (p : ℕ) : OptimumIndexSelectionInstance := (2, [[0, 0], [0, 1], [1, 0]], p)

private theorem three_wellFormed (p : ℕ) : WellFormed (three p) := by
  dsimp only [WellFormed, three]
  decide

private theorem three_two_accepted : optimumIndexSelectionDec (bitEncode (three 2)) = true := by
  simp only [optimumIndexSelectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨three_wellFormed 2, Finset.univ, ?_, by rw [Finset.card_univ, Fintype.card_fin]; decide⟩
  unfold IsIndexingSet value three
  decide

private theorem three_one_rejected : optimumIndexSelectionDec (bitEncode (three 1)) = false := by
  simp only [optimumIndexSelectionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, I, hI, hcard⟩
  have h1 : (⟨1, by decide⟩ : Fin (three 1).1) ∈ I := by
    obtain ⟨a, ha, hd⟩ := hI ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    obtain ⟨a, hlt⟩ := a
    match a, hlt with
    | 0, _ => exact absurd hd (by simp [value, three])
    | 1, _ => exact ha
  have h0 : (⟨0, by decide⟩ : Fin (three 1).1) ∈ I := by
    obtain ⟨a, ha, hd⟩ := hI ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    obtain ⟨a, hlt⟩ := a
    match a, hlt with
    | 0, _ => exact ha
    | 1, _ => exact absurd hd (by simp [value, three])
  have h2 : 2 ≤ I.card := by
    have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin (three 1).1)) ⊆ I := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h0
      · exact h1
    have h := Finset.card_le_card hsub
    rwa [Finset.card_pair (by decide)] at h
  have h3 : I.card ≤ 1 := hcard
  omega

-- Without records the empty set of attributes is an indexing set, however many attributes there
-- are.
example : optimumIndexSelectionDec
    (bitEncode ((1000000, [], 0) : OptimumIndexSelectionInstance)) = true := by
  simp only [optimumIndexSelectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; simp, ∅, fun r => r.elim0, by simp⟩

example : ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ q.eval (bitEncode (three 2)).length ∧
      R (bitEncode (three 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode (three 1)).length →
      R (bitEncode (three 1), w) = false) := by
  obtain ⟨q, R, hR, h⟩ := optimumIndexSelection_mem_NP
  refine ⟨q, R, hR, (h _).mp three_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (three 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [three_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.OptimumIndexSelectionMemNP
