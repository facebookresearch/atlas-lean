/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIDARTHE

/-!
# Tests for the SIDARTHE model

Examples of `field`, `sum_field`, `sum_eq_one`, `nonneg` and `eq_zero_of_field_eq_zero` for the
parameters with every rate equal to $1$: the field at a disease-free state and at a state with
infected individuals, and, for any parameters, the conservation and positivity statements along
any solution.
-/

open Set Domains.Biology.Epidemiology.SIDARTHE

namespace DomainsTest.Biology.Epidemiology.SIDARTHE

/-- The SIDARTHE parameters with every rate equal to `1`. -/
noncomputable def unitParams : Params :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
    one_pos⟩

-- A disease-free state with `S + H + E = 1` is an equilibrium.
example : field unitParams ![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] = 0 := by
  ext i
  fin_cases i <;> simp [field_eq, unitParams]

-- At the state with `S = I = 1/2` the susceptibles decrease at rate `S I = 1/4` and the infected
-- change at rate `S I - 3 I = -5/4`.
example : field unitParams ![1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0] =
    ![-1 / 4, -5 / 4, 1 / 2, 1 / 2, 0, 0, 1 / 2, 0] := by
  ext i
  fin_cases i <;> simp [field_eq, unitParams] <;> norm_num

-- The equations sum to zero at every state.
example (x : Fin 8 → ℝ) : ∑ i, field unitParams x i = 0 := sum_field unitParams x

-- The equilibrium characterisation applied to the disease-free state above.
example : (![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] : Fin 8 → ℝ) 0 +
    (![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] : Fin 8 → ℝ) 6 +
    (![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] : Fin 8 → ℝ) 7 = 1 := by
  have hx : field unitParams ![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] = 0 := by
    ext i
    fin_cases i <;> simp [field_eq, unitParams]
  have hsum : ∑ i, (![1 / 2, 0, 0, 0, 0, 0, 1 / 4, 1 / 4] : Fin 8 → ℝ) i = 1 := by
    simp [Fin.sum_univ_eight]
    norm_num
  exact (eq_zero_of_field_eq_zero unitParams hx).2.2.2.2.2 hsum

-- Along any solution started at non-negative fractions summing to `1`, every compartment stays in
-- `[0, 1]`.
example (p : Params) {x : ℝ → Fin 8 → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (field p (x t)) (Ici 0) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) (h₁ : ∑ i, x 0 i = 1) (t : ℝ) (ht : 0 ≤ t) (i : Fin 8) :
    0 ≤ x t i ∧ x t i ≤ 1 := by
  refine ⟨nonneg p hx h₀ t ht i, ?_⟩
  rw [← sum_eq_one p hx h₁ t ht]
  exact Finset.single_le_sum (fun j _ => nonneg p hx h₀ t ht j) (Finset.mem_univ i)

end DomainsTest.Biology.Epidemiology.SIDARTHE
