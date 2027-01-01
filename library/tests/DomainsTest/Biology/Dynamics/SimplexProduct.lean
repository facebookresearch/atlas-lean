/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SimplexProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lyapunov products on the two-strategy simplex

At a vertex, a zero coordinate may either be omitted or force the product to vanish,
depending on the reference state. The midpoint test distinguishes the unnormalized product.
-/

namespace DomainsTest.Biology.Dynamics.SimplexProduct

open Domains.Biology.Dynamics.SimplexProduct
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex)

/-- The first pure strategy. -/
private noncomputable def vertex : simplex (Fin 2) :=
  ⟨![1, 0], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- The state giving equal weight to both strategies. -/
private noncomputable def middle : simplex (Fin 2) :=
  ⟨fun _ => 1 / 2, fun _ => one_half_pos.le, by rw [Fin.sum_univ_two, add_halves]⟩

/-- A zero coordinate with zero weight is omitted, but a positive weight makes it decisive. -/
example : value (by decide) vertex vertex = 1 ∧ value (by decide) middle vertex = 0 := by
  constructor
  · rw [(rules (by decide) vertex vertex).2.1]
    norm_num [vertex, Fin.prod_univ_two]
  · exact (rules (by decide) middle vertex).2.2.2.2.mpr ⟨1, one_half_pos, rfl⟩

/-- At its own reference point the midpoint has value one half, not one. -/
example : value (by decide) middle middle = 1 / 2 := by
  rw [(rules (by decide) middle middle).2.1, Fin.prod_univ_two]
  simp only [middle, one_half_pos, ↓reduceIte]
  rw [← Real.rpow_add one_half_pos, add_halves, Real.rpow_one]

end DomainsTest.Biology.Dynamics.SimplexProduct
