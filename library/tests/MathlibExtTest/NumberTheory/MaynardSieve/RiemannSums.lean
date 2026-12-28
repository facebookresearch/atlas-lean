/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.RiemannSums
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests for Lipschitz profiles
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.RiemannSums

open MathlibExt.NumberTheory.MaynardSieve

/-- The indicator of the open simplex is a Lipschitz profile. -/
example (k : ℕ) :
    IsLipschitzProfile k fun x => if (∀ i, 0 < x i) ∧ ∑ i, x i < 1 then 1 else 0 :=
  isLipschitzProfile_of_contDiff contDiff_const

/-- The constant `1` does not vanish at the origin, so it is not a Lipschitz profile. -/
example : ¬ IsLipschitzProfile 1 fun _ => 1 := by
  rintro ⟨P, L, -, hP⟩
  simpa using hP 0

end MathlibExtTest.NumberTheory.MaynardSieve.RiemannSums
