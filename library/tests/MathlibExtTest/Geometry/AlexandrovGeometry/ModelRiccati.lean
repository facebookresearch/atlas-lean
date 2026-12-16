/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.ModelRiccati

/-!
# Tests for comparison with the model Riccati solution
-/

@[expose] public section

open Set Filter Topology AlexandrovGeometry

namespace MathlibExtTest.Geometry.AlexandrovGeometry.ModelRiccati

-- From the singular point, for `κ = 1`: a function with `u' + u ^ 2 + 1 ≤ 0` on `(0, π)` and
-- `u t - 1 / t → L ≤ 0` lies below `cot`.
example {u u' : ℝ → ℝ} {L : ℝ} (hu : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt u (u' t) t)
    (hricc : ∀ t ∈ Ioo 0 Real.pi, u' t + u t ^ 2 + 1 ≤ 0)
    (hlim : Tendsto (fun t ↦ u t - t⁻¹) (𝓝[>] 0) (𝓝 L)) (hL : L ≤ 0) :
    ∀ t ∈ Ioo 0 Real.pi, u t ≤ Real.cot t := by
  intro t ht
  have h := riccati_le_modelCos_div_modelSin_of_tendsto_sub_inv (κ := 1)
    (fun _ ↦ by simp) hu hricc hlim hL t ht
  simpa [modelCos_div_modelSin_of_pos one_pos] using h

-- The reverse comparison from the singular point, for `κ = 0`: `1 / t + 1` satisfies
-- `u' + u ^ 2 ≥ 0` on `(0, ∞)`, and lies above `1 / t`.
example (t : ℝ) (ht : 0 < t) : t⁻¹ ≤ t⁻¹ + 1 := by
  have h := modelCos_div_modelSin_le_riccati (κ := 0) (b := t + 1) (u := fun t ↦ t⁻¹ + 1)
    (u' := fun t ↦ -(t ^ 2)⁻¹) (fun h ↦ absurd h (lt_irrefl 0))
    (fun s hs ↦ (hasDerivAt_inv hs.1.ne').add_const 1)
    (fun s hs ↦ by
      have : 0 < s := hs.1
      rw [← inv_pow, add_zero]
      nlinarith [inv_pos.mpr this])
    (fun ε hε ↦ by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [modelCos_div_modelSin_zero_left]
      linarith) t ⟨ht, by linarith⟩
  rwa [modelCos_div_modelSin_zero_left] at h

-- From a regular point, for `κ = 1`: if `u' + u ^ 2 + 1 ≤ 0` on `(1, 2)` and `u 1 ≤ cot 1`, then
-- `u ≤ cot` on `[1, 2)`.
example {u u' : ℝ → ℝ} (huc : ContinuousWithinAt u (Ici 1) 1)
    (hu : ∀ t ∈ Ioo 1 2, HasDerivAt u (u' t) t)
    (hricc : ∀ t ∈ Ioo 1 2, u' t + u t ^ 2 + 1 ≤ 0) (hinit : u 1 ≤ Real.cot 1) :
    ∀ t ∈ Ico (1 : ℝ) 2, u t ≤ Real.cot t := by
  intro t ht
  have h := riccati_le_modelCos_div_modelSin_of_le_left (κ := 1) one_pos
    (fun _ ↦ by simpa using Real.two_le_pi) huc hu hricc
    (by simpa [modelCos_div_modelSin_of_pos one_pos] using hinit) t ht
  simpa [modelCos_div_modelSin_of_pos one_pos] using h

-- The reverse comparison from a regular point, for `κ = -1`: if `u' + u ^ 2 - 1 ≥ 0` on `(1, 2)`
-- and `u 1 ≥ coth 1`, then `u ≥ coth` on `[1, 2)`.
example {u u' : ℝ → ℝ} (huc : ContinuousWithinAt u (Ici 1) 1)
    (hu : ∀ t ∈ Ioo 1 2, HasDerivAt u (u' t) t)
    (hricc : ∀ t ∈ Ioo 1 2, 0 ≤ u' t + u t ^ 2 - 1)
    (hinit : Real.cosh 1 / Real.sinh 1 ≤ u 1) :
    ∀ t ∈ Ico (1 : ℝ) 2, Real.cosh t / Real.sinh t ≤ u t := by
  intro t ht
  have h := modelCos_div_modelSin_le_riccati_of_le_left (κ := -1) one_pos (by norm_num) huc hu
    (fun s hs ↦ by linarith [hricc s hs])
    (by simpa [modelCos_div_modelSin_of_neg (neg_lt_zero.mpr one_pos)] using hinit) t ht
  simpa [modelCos_div_modelSin_of_neg (neg_lt_zero.mpr one_pos)] using h

end MathlibExtTest.Geometry.AlexandrovGeometry.ModelRiccati
