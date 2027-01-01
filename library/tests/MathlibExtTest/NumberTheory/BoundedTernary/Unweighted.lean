/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.Unweighted
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- The estimate applies with the same cutoff in both variables.
example (ψ : SignCharacter) :
    |1 - ψ.L 1| ≤ 1 + 4 * ψ.q := by
  simpa [ψ.coeff_mul.1] using ψ.summatory_error ψ.bounded (by decide : 0 < 1)
    (by decide : 1 ≤ 1)
