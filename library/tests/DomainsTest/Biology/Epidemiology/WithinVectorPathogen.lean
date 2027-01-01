/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WithinVectorPathogen
import Mathlib.Tactic.NormNum

/-!
# Tests for the within-vector predator–prey model of dengue

* With `v_c = μ_v = K = β_v = E_p = 1`, `α = 2` and `δ = 3/2`, the threshold is
  `δ / (β_v K (α - δ E_p)) = 3 > 1 = v_c²`; the disease-free equilibrium `(1, 0)` is a zero of the
  field, and every solution with positive initial populations converges to it
  (`tendsto_diseaseFreeEq`).
* With the same parameters but `δ = 1/2`, the threshold is `1/3 < 1 = v_c²`, and the point
  `(1/3, 8/9)` with a positive pathogen population is a zero of the field: above the threshold a
  coexistence equilibrium appears.
-/

namespace DomainsTest.Biology.Epidemiology.WithinVectorPathogen

open Filter Topology
open Domains.Biology.Epidemiology.WithinVectorPathogen

-- `v_c = μ_v = K = β_v = E_p = 1`, `α = 2`, `δ = 3/2`.
private noncomputable def p₁ : Params where
  vc := 1
  μv := 1
  K := 1
  βv := 1
  Ep := 1
  α := 2
  δ := 3 / 2
  vc_pos := one_pos
  μv_pos := one_pos
  K_pos := one_pos
  βv_pos := one_pos
  Ep_pos := one_pos
  α_pos := two_pos
  δ_pos := by norm_num

example : p₁.field p₁.diseaseFreeEq = (0, 0) := by
  norm_num [Params.field, Params.diseaseFreeEq, p₁]

example (z : ℝ → ℝ × ℝ) (hz : p₁.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (1, 0)) := by
  have h := p₁.tendsto_diseaseFreeEq (by norm_num [p₁]) (by norm_num [p₁]) hz h₀₁ h₀₂
  simpa [Params.diseaseFreeEq, p₁] using h

-- `v_c = μ_v = K = β_v = E_p = 1`, `α = 2`, `δ = 1/2`.
private noncomputable def p₂ : Params where
  vc := 1
  μv := 1
  K := 1
  βv := 1
  Ep := 1
  α := 2
  δ := 1 / 2
  vc_pos := one_pos
  μv_pos := one_pos
  K_pos := one_pos
  βv_pos := one_pos
  Ep_pos := one_pos
  α_pos := two_pos
  δ_pos := by norm_num

example : p₂.δ / (p₂.βv * p₂.K * (p₂.α - p₂.δ * p₂.Ep)) < p₂.vc ^ 2 := by
  norm_num [p₂]

example : p₂.field (1 / 3, 8 / 9) = (0, 0) := by
  norm_num [Params.field, p₂]

end DomainsTest.Biology.Epidemiology.WithinVectorPathogen
