/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverMemNP

/-!
# EXACT COVER NP membership tests

The tests decide four instances and extract the verifier that NP membership provides: it accepts
a short certificate for an instance with an exact cover and for an encoding that writes the number
`2` without its most significant bit, and it rejects every short certificate for a well-formed
instance without an exact cover and for an encoding whose subset lists `2` twice, once in each
form, which a comparison of raw payloads would take for two different elements.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExactCover

-- The condition of `ExactCoverFeasible` for one element, in a form that `decide` evaluates.
private theorem existsUnique_iff {sub : List (List ℕ)} {x : ℕ} :
    (∃! s ∈ sub, x ∈ s) ↔ ∃ s ∈ sub, x ∈ s ∧ ∀ t ∈ sub, x ∈ t → t = s := by
  constructor
  · rintro ⟨s, ⟨hs, hxs⟩, hu⟩
    exact ⟨s, hs, hxs, fun t ht hxt => hu t ⟨ht, hxt⟩⟩
  · rintro ⟨s, hs, hxs, hu⟩
    exact ⟨s, ⟨hs, hxs⟩, fun t ht => hu t ht.1 ht.2⟩

-- Feasibility, with the chosen subcollection ranging over the sublists of the instance.
private theorem feasible_iff (n : ℕ) (C : List (List ℕ)) :
    ExactCoverFeasible (n, C) ↔
      ∃ sub ∈ C.sublists, ∀ x < n, ∃ s ∈ sub, x ∈ s ∧ ∀ t ∈ sub, x ∈ t → t = s := by
  simp only [ExactCoverFeasible, List.mem_sublists, existsUnique_iff]

-- Four overlapping subsets of `{0, 1, 2, 3}`; `[0, 1]` and `[2, 3]` cover each element once.
private def four : ExactCoverInstance := (4, [[0, 1], [1, 2], [2, 3], [3]])

private theorem four_accepted : exactCoverDec (bitEncode four) = true := by
  classical
  simp only [exactCoverDec, bitDecode_bitEncode, decide_eq_true_eq, four]
  exact ⟨by unfold WellFormed; decide, (feasible_iff _ _).mpr (by decide)⟩

-- Two overlapping subsets of `{0, 1, 2}`: covering `0` and `2` covers `1` twice.
private def overlap : ExactCoverInstance := (3, [[0, 1], [1, 2]])

private theorem overlap_rejected : exactCoverDec (bitEncode overlap) = false := by
  classical
  simp only [exactCoverDec, bitDecode_bitEncode, decide_eq_false_iff_not, overlap, not_and]
  intro _
  rw [feasible_iff]
  decide

-- The instance `(3, [[0, 1], [2]])`, with `2` written as the payload `false` instead of its
-- canonical binary code `false, true` (least significant bit first); the decoder reads the
-- missing most significant bit as `1`.
private def noncanonical : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (bitEncode ([0, 1] : List ℕ)) ++ delimit (delimit [false])

private theorem noncanonical_decode :
    bitDecode (α := ExactCoverInstance) noncanonical = some (3, [[0, 1], [2]]) := by
  decide

example : noncanonical ≠ bitEncode ((3, [[0, 1], [2]]) : ExactCoverInstance) := by
  decide

private theorem noncanonical_accepted : exactCoverDec noncanonical = true := by
  classical
  simp only [exactCoverDec, noncanonical_decode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, (feasible_iff _ _).mpr (by decide)⟩

-- The instance `(3, [[0, 1], [2, 2]])`, whose second subset writes `2` once as its canonical code
-- `false, true` and once as `false`: the two payloads differ, but they decode to the same number,
-- so the subset repeats an element and the instance is malformed.
private def repeated : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (bitEncode ([0, 1] : List ℕ)) ++
    delimit (delimit (bitEncode (2 : ℕ)) ++ delimit [false])

private theorem repeated_decode :
    bitDecode (α := ExactCoverInstance) repeated = some (3, [[0, 1], [2, 2]]) := by
  decide

private theorem repeated_rejected : exactCoverDec repeated = false := by
  classical
  simp only [exactCoverDec, repeated_decode, decide_eq_false_iff_not, not_and]
  intro hw
  exact absurd (hw [2, 2] (by simp)).1 (by decide)

-- The verifier of NP membership accepts a short certificate exactly on the yes-instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode four).length ∧ R (bitEncode four, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonical.length ∧ R (noncanonical, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode overlap).length →
      R (bitEncode overlap, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval repeated.length → R (repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := exactCover_mem_NP
  refine ⟨p, R, hR, (h _).mp four_accepted, (h _).mp noncanonical_accepted, fun w hw => ?_,
    fun w hw => ?_⟩
  · cases hr : R (bitEncode overlap, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [overlap_rejected] at ha
      contradiction
  · cases hr : R (repeated, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [repeated_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.ExactCoverMemNP
