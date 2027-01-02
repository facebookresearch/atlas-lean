/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch
import Mathlib.Tactic.NormNum

/-! # Tests for the two-patch mating-preference model

At the parameters `ex` (`b = 2`, `β = 2`, `d = 1`, `c = 1`, `p = 1/2`) the symmetric mixed state
has every coordinate `(b (β + 1) - 2 d) / (4 c) = 1`; at `exFlat` (`b = 2`, `β = 1`, `d = 1`,
`c = 1`, `p = 1`) there is no mating preference. -/

open Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch

namespace DomainsTest.Biology.PopulationGenetics.MatingPreferenceTwoPatch

/-- Parameters with a mating preference: `b = 2`, `β = 2`, `d = 1`, `c = 1` and `p = 1/2`. -/
noncomputable def ex : Params := { b := 2, β := 2, d := 1, c := 1, c_pos := one_pos, p := 1 / 2 }

theorem ex_admissible : ex.Admissible := by
  constructor <;> norm_num [ex]

-- At `(1, 0, 0, 0)` the first component is `1 · (2 · 2 / 1 - 1 - 1) = 2`; nothing migrates in.
example : ex.field ![1, 0, 0, 0] 0 = 2 := by
  rw [Params.field_eq]
  norm_num [ex]

-- At `(0, 1, 1, 0)` the third component is `1 · (2 · 2 - 1 - 1) + 0 = 2`.
example : ex.field ![0, 1, 1, 0] 2 = 2 := by
  rw [Params.field_eq]
  norm_num [ex]

-- `ζ = (β b - d) / c = (2 · 2 - 1) / 1 = 3`.
example : ex.zeta = 3 := by
  rw [Params.zeta_eq]
  norm_num [ex]

-- The isolated state `(ζ, 0, 0, ζ)` is an equilibrium.
example : ex.field ![ex.zeta, 0, 0, ex.zeta] = 0 :=
  (Params.equilibria ex_admissible).2.2.2.2.2.2.1

-- The symmetric mixed state is `(1, 1, 1, 1)`, an equilibrium.
example : ex.field (fun _ => 1) = 0 := by
  have h := (Params.equilibria ex_admissible).2.2.2.2.2.2.2.2.2.2
  have hm : (ex.b * (ex.β + 1) - 2 * ex.d) / (4 * ex.c) = 1 := by norm_num [ex]
  rwa [hm] at h

-- The same state, checked on the first coordinate from the formula.
example : ex.field ![1, 1, 1, 1] 0 = 0 := by
  rw [Params.field_eq]
  norm_num [ex]

/-- Parameters without mating preference: `b = 2`, `β = 1`, `d = 1`, `c = 1` and `p = 1`. -/
noncomputable def exFlat : Params := { b := 2, β := 1, d := 1, c := 1, c_pos := one_pos, p := 1 }

theorem exFlat_admissible : exFlat.Admissible := by
  constructor <;> norm_num [exFlat]

-- Every point of the line `(ζ - x, x, x, ζ - x)` is an equilibrium.
example (x : ℝ) : exFlat.field ![exFlat.zeta - x, x, x, exFlat.zeta - x] = 0 :=
  (Params.noPreference_segments exFlat_admissible (by norm_num [exFlat]) x).1

-- At every point of the line `(ζ - x, x, ζ - x, x)` the derivative of the field vanishes along the
-- line, in the direction `(-1, 1, -1, 1)`.
example (x : ℝ) : ∃ L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ,
    HasFDerivAt exFlat.field L ![exFlat.zeta - x, x, exFlat.zeta - x, x] ∧ L ![-1, 1, -1, 1] = 0 :=
  (Params.noPreference_segments exFlat_admissible (by norm_num [exFlat]) x).2.2.2

end DomainsTest.Biology.PopulationGenetics.MatingPreferenceTwoPatch
