/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.PartialPivotLUGrowth

/-! # Boundary dimensions for the partial-pivot growth theorem -/

namespace Cslib.Algorithms.Lean.Numerical.PartialPivotLU.Tests

-- The column maxima impose no nonemptiness assumption on the factorization.
example (A : Matrix (Fin 0) (Fin 0) ℝ) :
    (factor A).perm.permMatrix ℝ * A = (factor A).lower * (factor A).upper :=
  (factor_spec_and_growth A).1

-- A single column has growth factor at most one, even when its only entry is zero.
example (A : Matrix (Fin 1) (Fin 1) ℝ) : |(factor A).upper 0 0| ≤ |A 0 0| := by
  obtain ⟨_, _, _, _, _, growth⟩ := factor_spec_and_growth A
  simpa [Finset.univ_unique] using growth 0

end Cslib.Algorithms.Lean.Numerical.PartialPivotLU.Tests
