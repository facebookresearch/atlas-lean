/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.FearFrustrationSEIR
import Mathlib.Tactic.NormNum

/-! Tests for `Domains.Biology.Epidemiology.FearFrustrationSEIR`: the endemic formula and an
equilibrium at explicit parameters, both directions of the endemic characterization, and the
uniqueness of the nonnegative equilibrium below the basic threshold and above the frustration
threshold. -/

open WantedExt.Biology.FearFrustrationSEIRWanted

namespace DomainsTest.Biology.Epidemiology.FearFrustrationSEIR

-- With `β = 2`, `κ = γ = M = q = 1` and `ω = 0`, `Θ = 1` and the endemic formula is `(1, 1)`.
example : endemicState 2 1 1 1 1 0 = ![1, 1] := by
  ext i
  fin_cases i <;> norm_num [endemicState]

-- `(1, 1)` is an equilibrium there: `2 (1 - 1/2) · 1 - 1 = 0` and `1 - 1 = 0`.
example : field 2 1 1 1 1 0 ![1, 1] = 0 := by
  ext i
  fin_cases i <;> norm_num [field]

-- The theorem's characterization: the endemic formula is a positive equilibrium in this endemic
-- case (`0 < β - γ = 1` and `ω (β - γ) = 0 < γ`).
example : 0 < endemicState 2 1 1 1 1 0 0 ∧ 0 < endemicState 2 1 1 1 1 0 1 ∧
    field 2 1 1 1 1 0 (endemicState 2 1 1 1 1 0) = 0 :=
  ((fear_frustration_seir_regimes 2 1 1 1 1 0 (by norm_num) one_pos one_pos one_pos le_rfl
    ⟨le_rfl, zero_le_one⟩).2.1).2 ⟨by norm_num, by norm_num⟩

-- The converse direction: below the basic threshold (`β = 1/2 < γ = 1`) the endemic formula is
-- not a positive equilibrium.
example : ¬ (0 < endemicState (1 / 2) 1 1 1 2 1 0 ∧ 0 < endemicState (1 / 2) 1 1 1 2 1 1 ∧
    field (1 / 2) 1 1 1 2 1 (endemicState (1 / 2) 1 1 1 2 1) = 0) := fun h => by
  have := ((fear_frustration_seir_regimes (1 / 2) 1 1 1 2 1 (by norm_num) one_pos one_pos one_pos
    (by norm_num) ⟨zero_le_one, le_rfl⟩).2.1).1 h
  norm_num at this

-- Below the basic threshold (`β = 1/2 < γ = 1`) the origin is the only nonnegative equilibrium.
example (a : Fin 2 → ℝ) (ha : 0 ≤ a 0 ∧ 0 ≤ a 1) (h : field (1 / 2) 1 1 1 2 1 a = 0) : a = 0 :=
  ((fear_frustration_seir_regimes (1 / 2) 1 1 1 2 1 (by norm_num) one_pos one_pos one_pos
    (by norm_num) ⟨zero_le_one, le_rfl⟩).2.2.1 (by norm_num)).1 a ha h

-- Above the frustration threshold (`β = 4`, `γ = 1`, `ω = 1`, so `γ < ω (β - γ) = 3`) the origin
-- is the only nonnegative equilibrium.
example (a : Fin 2 → ℝ) (ha : 0 ≤ a 0 ∧ 0 ≤ a 1) (h : field 4 1 1 1 2 1 a = 0) : a = 0 :=
  ((fear_frustration_seir_regimes 4 1 1 1 2 1 (by norm_num) one_pos one_pos one_pos
    (by norm_num) ⟨zero_le_one, le_rfl⟩).2.2.2.2 (by norm_num)).1 a ha h

end DomainsTest.Biology.Epidemiology.FearFrustrationSEIR
