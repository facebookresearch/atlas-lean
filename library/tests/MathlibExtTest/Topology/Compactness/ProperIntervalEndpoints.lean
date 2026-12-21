/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactness.ProperIntervalEndpoints
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Reflection, a constant map, and alternating approaches to the boundary -/

open Set Filter Real Topology

namespace ProperIntervalEndpointsTest

local notation "I" => Ioo (0 : ℝ) 1
local notation "D" => (fun x : I ↦ min (x : ℝ) (1 - (x : ℝ)))

private def flip (x : I) : I := ⟨1 - (x : ℝ), sub_pos.mpr x.2.2, by linarith [x.2.1]⟩

private theorem same_distance (x : I) : D (flip x) = D x := by
  change min (1 - (x : ℝ)) (1 - (1 - (x : ℝ))) = min (x : ℝ) (1 - (x : ℝ))
  rw [sub_sub_cancel, min_comm]

-- Reflection exchanges the ends. The reverse implication proves it is proper.
private theorem flip_proper : IsProperMap flip := by
  have hc : Continuous flip := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  apply (isProperMap_iff_endpoint_distance hc).mpr
  intro ε he
  exact ⟨ε, he, fun x hx ↦ (same_distance x) ▸ hx⟩

-- The forward implication excludes a map trapped at the midpoint.
example : ¬ IsProperMap (fun _ : I ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
  intro hp
  obtain ⟨δ, hd, h⟩ := (isProperMap_iff_endpoint_distance continuous_const).mp hp (1 / 4)
    (by norm_num)
  let t := min (δ / 2) (1 / 4)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have hs : t ≤ 1 / 4 := min_le_right _ _
  let x : I := ⟨t, ht, by linarith⟩
  have hx : D x < δ := lt_of_le_of_lt (min_le_left _ _) (by
    change t < δ
    linarith [show t ≤ δ / 2 from min_le_left _ _])
  have bad := h x hx
  norm_num at bad

private noncomputable def nearZero (n : ℕ) : I := ⟨(1 / ((n : ℝ) + 1)) / 2, by
  change 0 < (1 / ((n : ℝ) + 1)) / 2
  positivity, by
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [show (0 : ℝ) ≤ n by positivity])
  linarith⟩

private theorem nearZero_limit : Tendsto (fun n ↦ (nearZero n : ℝ)) atTop (𝓝 0) := by
  simpa [nearZero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2

-- A subsequence of the reflected inputs cannot return to the midpoint.
example : ¬ Tendsto (fun n ↦ flip (nearZero (2 * n))) atTop
    (𝓝 (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
  intro h
  exact no_interior_image_subseq_of_tendsto_zero flip_proper nearZero_limit (fun n ↦ 2 * n)
    (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by decide)) ⟨_, h⟩

-- Alternating near opposite ends does not require convergence to either one.
private noncomputable def osc (n : ℕ) : I :=
  if Even n then nearZero n else flip (nearZero n)

example : Tendsto (fun n ↦ D (flip (osc n))) atTop (𝓝 0) := by
  apply (tendsto_endpoint_distance_and_no_interior_subseq flip_proper ?_).1
  have h (n : ℕ) : D (osc n) = D (nearZero n) := by
    by_cases hn : Even n
    · simp [osc, hn]
    · simpa [osc, hn] using same_distance (nearZero n)
  simp_rw [h]
  exact squeeze_zero' (Eventually.of_forall fun n ↦ (lt_min (nearZero n).2.1
    (sub_pos.mpr (nearZero n).2.2)).le) (Eventually.of_forall fun n ↦ min_le_left _ _) nearZero_limit

end ProperIntervalEndpointsTest
