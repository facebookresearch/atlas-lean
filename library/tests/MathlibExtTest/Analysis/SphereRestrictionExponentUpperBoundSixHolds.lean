/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundSixHolds

/-!
# Bounds on the sphere restriction exponent
-/

open scoped ENNReal
open MathlibExt.Analysis.SphereRestrictionExponentWanted

example : restrictionExponent ∈ Set.Icc (3 : ℝ≥0∞) 6 :=
  ⟨lowerBoundThree_holds, upperBoundSix_holds⟩

example : ∃ p : ℝ≥0∞, FiniteAdmissibleExponent p ∧ p < 7 := by
  have h : restrictionExponent ≤ 6 := upperBoundSix_holds
  by_contra! hn
  have h7 : 7 ≤ restrictionExponent := le_sInf fun p hp ↦ hn p hp
  exact (by norm_num : ¬ (7 : ℝ≥0∞) ≤ 6) (h7.trans h)
