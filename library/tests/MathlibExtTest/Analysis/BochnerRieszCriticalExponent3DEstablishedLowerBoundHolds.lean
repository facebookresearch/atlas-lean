/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BochnerRieszCriticalExponent3DEstablishedLowerBoundHolds

/-!
# Consequences of the lower bound for the 3D critical Bochner--Riesz exponent

The tests apply `MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted.establishedLowerBound_holds`:
the infimum `C77` is at least `3`, so it is neither `0` nor below `3`, and every admissible
threshold, in particular a hypothetical admissible threshold `Γ` with `Γ ≤ 13 / 4`, lies in
`[3, ∞]`.
-/

@[expose] public section

open scoped ENNReal
open MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

namespace MathlibExtTest.Analysis.BochnerRieszCriticalExponent3DEstablishedLowerBoundHolds

example : (3 : ENNReal) ≤ C77 := establishedLowerBound_holds

example : ¬ C77 < 3 := not_lt.mpr establishedLowerBound_holds

example : C77 ≠ 0 := by
  intro h
  have h3 : (3 : ENNReal) ≤ C77 := establishedLowerBound_holds
  rw [h] at h3
  norm_num at h3

example : (2 : ENNReal) < C77 :=
  lt_of_lt_of_le (by norm_num) establishedLowerBound_holds

example (Γ : ENNReal) (hΓ : AdmissibleGamma Γ) : 3 ≤ Γ :=
  establishedLowerBound_holds.trans (sInf_le hΓ)

example (Γ : ENNReal) (hΓ : Γ ∈ admissibleGammas) (hle : Γ ≤ 13 / 4) :
    3 ≤ C77 ∧ C77 ≤ 13 / 4 :=
  ⟨establishedLowerBound_holds, (sInf_le hΓ).trans hle⟩

end MathlibExtTest.Analysis.BochnerRieszCriticalExponent3DEstablishedLowerBoundHolds
