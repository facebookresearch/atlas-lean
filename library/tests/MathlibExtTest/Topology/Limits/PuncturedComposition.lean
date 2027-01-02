/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Limits.PuncturedComposition
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests for hitting or avoiding the hole in the outer domain -/

open Set Filter Topology Function

namespace PuncturedCompositionTest

private noncomputable def spike (y : ℝ) : ℝ := if y = 0 then 1 else 0
private noncomputable def q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
private lemma hpos (n : ℕ) : 0 < q n := by unfold q; positivity

private lemma spike_limit (B : Set ℝ) : Tendsto spike (𝓝[B \ {0}] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := B \ {0}) (a := 0)] with y hy
  have h : y ≠ 0 := hy.2
  simp [spike, h]

-- A wrong outer value does no harm if the inner sequence never lands at zero.
example : Tendsto (spike ∘ q) atTop (𝓝 0) := by
  apply (tendsto_comp_punctured_iff (B := univ) (by simpa using hq) (spike_limit _)).mpr
  exact Or.inr (.of_forall fun n ↦ (hpos n).ne')

-- Inserting zeros on all even indices breaks the composition while preserving the inner limit.
private noncomputable def withZeros (n : ℕ) : ℝ := if Even n then 0 else q n
private lemma hz : Tendsto withZeros atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hq
  · unfold withZeros; split <;> simp [le_of_lt (hpos n)]
  · unfold withZeros; split <;> simp [le_of_lt (hpos n)]

example : ¬ Tendsto (spike ∘ withZeros) atTop (𝓝 0) := by
  intro h
  have hor := (tendsto_comp_punctured_iff (B := univ) (by simpa using hz) (spike_limit _)).mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hor.resolve_left (by simp [spike]))
  exact hN (2 * N) (by omega) (by simp [withZeros])

-- Zero is isolated in the intermediate domain {0}. Its punctured filter is bottom,
-- but the source is not: the composite tends to the actual value spike(0) = 1.
example : Tendsto (spike ∘ fun _ : ℝ ↦ (0 : ℝ)) (𝓝[(univ : Set ℝ) \ {0}] 0) (𝓝 1) := by
  apply tendsto_comp_real_of_mapsTo_of_value_at_intermediate (B := {0}) (b := 0)
  · exact fun _ _ ↦ mem_singleton 0
  · exact tendsto_const_nhds
  · simp
  · simp [spike]

-- The intermediate point need not belong to B: there is no value condition in this case.
example : Tendsto (spike ∘ id) (𝓝[Ioi (0 : ℝ) \ {0}] 0) (𝓝 0) := by
  have hacc : AccPt (0 : ℝ) (𝓟 (Ioi 0)) := by
    have hs : Ioi (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      exact ⟨And.left, fun hx ↦ ⟨hx, (show 0 < x from hx).ne'⟩⟩
    rw [accPt_principal_iff_nhdsWithin, hs]
    infer_instance
  apply tendsto_comp_real_of_value_at_intermediate hacc hacc
  · exact fun _ hx ↦ hx
  · exact tendsto_id.mono_left nhdsWithin_le_nhds
  · exact spike_limit _
  · simp

example : ¬ ∀ f g : ℝ → ℝ, Tendsto f (𝓝[≠] 0) (𝓝 0) → Tendsto g (𝓝[≠] 0) (𝓝 0) →
    Tendsto (g ∘ f) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨f, g, hf, hg, _, hbad⟩ := exists_punctured_limits_not_tendsto_comp
  exact fun h ↦ hbad (h f g hf hg)

end PuncturedCompositionTest
