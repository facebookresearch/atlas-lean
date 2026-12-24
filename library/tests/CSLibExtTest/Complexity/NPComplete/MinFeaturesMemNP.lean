/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinFeaturesMemNP

/-!
# MIN-FEATURES NP membership tests

The tests decide an instance with a sufficient single feature, an instance with none, and two
instances with no examples, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinFeaturesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinFeatures

-- The target copies feature `0`, so the feature set `{0}` is sufficient.
private abbrev copyFirst : MinFeaturesInstance :=
  (2, [([false, false], false), ([false, true], false), ([true, false], true),
    ([true, true], true)], 1)

private theorem copyFirst_accepted : minFeaturesDec (bitEncode copyFirst) = true := by
  classical
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, {0}, rfl, by decide⟩

-- The target is the exclusive or of both features, so no single feature is sufficient.
private abbrev parity : MinFeaturesInstance :=
  (2, [([false, false], false), ([false, true], true), ([true, false], true),
    ([true, true], false)], 1)

private theorem parity_rejected : minFeaturesDec (bitEncode parity) = false := by
  classical
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hcard, hsuff⟩
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hcard
  revert j hsuff
  decide

-- With no examples, an instance is accepted exactly when `n ≤ f`.
example : minFeaturesDec (bitEncode ((3, [], 2) : MinFeaturesInstance)) = true := by
  classical
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], {0, 1}, rfl, by simp⟩

example : minFeaturesDec (bitEncode ((1, [], 2) : MinFeaturesInstance)) = false := by
  classical
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hcard, -⟩
  have := S.card_le_univ
  simp [hcard] at this

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode copyFirst).length ∧
      R (bitEncode copyFirst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode parity).length →
      R (bitEncode parity, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minFeatures_mem_NP
  refine ⟨p, R, hR, (h _).mp copyFirst_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode parity, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [parity_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinFeaturesMemNP
