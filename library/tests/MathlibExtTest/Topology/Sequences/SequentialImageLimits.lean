/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.SequentialImageLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Sequence tests with no limit specified in advance -/

open Filter Set Topology Function

namespace SequentialImageLimitsTest

-- A known common limit gives convergence along the particular reciprocal sequence.
example : ∃ b : ℝ, Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 b) := by
  have h : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2
  exact (exists_limit_iff_every_image_sequence_converges _ _).mp ⟨0, h⟩ _
    tendsto_one_div_add_atTop_nhds_zero_nat

-- Conversely a filter may distinguish just one point; the function is not globally constant.
example : ∃ b : ℝ, Tendsto (fun x : Bool ↦ if x then (4 : ℝ) else -1) (pure true) (𝓝 b) := by
  apply (exists_limit_iff_every_image_sequence_converges _ _).mpr
  intro u hu
  refine ⟨4, tendsto_const_nhds.congr' ?_⟩
  have he : ∀ᶠ n in atTop, u n = true := tendsto_pure.mp hu
  filter_upwards [he] with n hn
  simp [hn]

-- The value at the removed point need not be the common image limit.
private noncomputable def f (x : ℝ) : ℝ := if x = 0 then 9 else 2

example : ∃ b : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 b) ∧ b ≠ f 0 := by
  have ha : AccPt (0 : ℝ) (𝓟 univ) := accPt_principal_iff_nhdsWithin.mpr (by
    simpa only [sdiff_eq, univ_inter] using (inferInstance : (𝓝[≠] (0 : ℝ)).NeBot))
  obtain ⟨b, hb⟩ := exists_punctured_real_limit_of_convergent_image_sequences ha f (by
    intro u hu _
    refine ⟨2, tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)⟩
    have hne : u n ≠ 0 := (hu n).2
    simp [f, hne])
  have hb' : Tendsto f (𝓝[≠] 0) (𝓝 b) := by simpa only [sdiff_eq, univ_inter] using hb
  have h₂ : Tendsto f (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0)] with x hx
    have hne : x ≠ 0 := hx
    simp [f, hne]
  exact ⟨b, hb', by rw [tendsto_nhds_unique hb' h₂]; norm_num [f]⟩

-- A nonconstant real function cannot send every input sequence to a convergent one.
example : ¬ ∀ u : ℕ → ℝ, ∃ b : ℝ, Tendsto (id ∘ u) atTop (𝓝 b) := by
  intro h
  exact zero_ne_one (constant_of_every_image_sequence_converges id h 0 1)

end SequentialImageLimitsTest
