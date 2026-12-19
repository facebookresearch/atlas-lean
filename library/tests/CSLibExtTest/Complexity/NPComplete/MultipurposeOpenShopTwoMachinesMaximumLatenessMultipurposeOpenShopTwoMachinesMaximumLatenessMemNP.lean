/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessMultipurposeOpenShopTwoMachinesMaximumLatenessMemNP

/-!
# Tests for `OMPM2||L_max` membership in NP

A two-job instance with a negative lateness bound is accepted by the decision problem, and hence
has a short certificate accepted by the NP verifier; an instance with an unmeetable due date and a
malformed instance are rejected, and no short certificate makes the verifier accept them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness.Test

open MetaMathlibExt.BitstringEncoding

/-- Two stages `μ_1 = {M_1}` and `μ_2 = {M_2}`, two jobs with processing times `(2, 1)` and
`(1, 2)`, due dates `4` and `5`, and the lateness bound `y = 0 - 1 = -1`. -/
def yesInstance : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[2, 1], [1, 2]], [4, 5], (0, 1))

/-- The same shop with the due date `1` for the first job, below its processing time `2` in the
first stage. -/
def noInstance : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[2, 1], [1, 2]], [1, 5], (0, 0))

/-- An instance listing one due date for two jobs is malformed. -/
def malformedInstance : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[2, 1], [1, 2]], [4], (0, 0))

theorem yesInstance_accepted :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode yesInstance) = true := by
  simp only [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩,
    fun j s => if j.val = 0 then (if s.val = 0 then 0 else 2) else (if s.val = 0 then 2 else 0),
    fun _ s => if s.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_, ?_⟩
  · unfold MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule
    decide
  · decide

theorem noInstance_rejected :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode noInstance) = false := by
  simp only [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, _, -, hk⟩
  let j : Job noInstance := ⟨0, by decide⟩
  let s : Stage noInstance := ⟨0, by decide⟩
  have h := (Nat.add_le_add_right (Finset.le_sup
    (f := fun r => σ j r + processingTime noInstance j r) (Finset.mem_univ s)) _).trans (hk j)
  change σ j s + 2 + 0 ≤ 1 + 0 at h
  omega

theorem malformedInstance_rejected :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode malformedInstance) = false := by
  simp only [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  exact absurd h (by decide)

/-- The NP verifier accepts some polynomially short certificate for the yes-instance. -/
theorem yesInstance_certified : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
        R (bitEncode yesInstance, w) = true := by
  obtain ⟨p, R, hR, h⟩ := multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP
  exact ⟨p, R, hR, (h _).mp yesInstance_accepted⟩

/-- The NP verifier rejects every short certificate for the no-instance and for the malformed
instance. -/
theorem rejected_uncertified : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode noInstance).length →
        R (bitEncode noInstance, w) = false) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode malformedInstance).length →
        R (bitEncode malformedInstance, w) = false := by
  obtain ⟨p, R, hR, h⟩ := multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_, fun w hw => ?_⟩
  · have hn := noInstance_rejected
    rw [← Bool.not_eq_true] at hn ⊢
    exact fun hr => hn ((h _).mpr ⟨w, hw, hr⟩)
  · have hn := malformedInstance_rejected
    rw [← Bool.not_eq_true] at hn ⊢
    exact fun hr => hn ((h _).mpr ⟨w, hw, hr⟩)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness.Test
