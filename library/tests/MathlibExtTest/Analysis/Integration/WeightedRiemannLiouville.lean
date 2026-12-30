/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Integration.WeightedRiemannLiouville

open MeasureTheory Set WantedExt.Economics.Finance
open scoped ContinuousMapZero

namespace WeightedRiemannLiouvilleTest

local instance instZeroInterval : Zero (Icc (1 : ℝ) 2) := ⟨⟨1, le_rfl, by norm_num⟩⟩

-- At the left endpoint the singular kernel for the first pair is integrable and integrates to zero.
example (f : C(Icc (1 : ℝ) 2, ℝ)₀) :
    let k := fun s : ℝ => (1 - s) ^ ((1 : ℝ) / 4 - 1) *
      (if hs : s ∈ Icc (1 : ℝ) 2 then s ^ (-(1 : ℝ) / 4) * f ⟨s, hs⟩ else 0)
    IntervalIntegrable k volume 0 1 ∧ (∫ s in (0 : ℝ)..1, k s) = 0 := by
  intro k
  obtain ⟨hi, L, hL, _, _⟩ := weighted_riemannLiouville_denseRange 1 2 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 4) (-1 / 4)
    (Or.inl (by norm_num))
  refine ⟨hi f 0, ?_⟩
  have he := hL f 0
  rw [map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne')

-- The second pair can approximate a prescribed terminal value using its integral formula.
example (a ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(Icc (1 : ℝ) 2, ℝ)₀,
      |(Real.Gamma (1 / 2))⁻¹ * (∫ s in (0 : ℝ)..2, (2 - s) ^ ((1 : ℝ) / 2 - 1) *
        (if hs : s ∈ Icc (1 : ℝ) 2 then s ^ ((1 : ℝ) / 4) * f ⟨s, hs⟩ else 0)) - a| < ε := by
  obtain ⟨_, L, hL, _, hd⟩ := weighted_riemannLiouville_denseRange 1 2 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 2) (1 / 4)
    (Or.inr (by norm_num))
  let t : Icc (1 : ℝ) 2 := ⟨2, by norm_num⟩
  let g : C(Icc (1 : ℝ) 2, ℝ)₀ :=
    ⟨⟨fun s => (s.val - 1) * a, by fun_prop⟩, by change (1 - 1) * a = 0; simp⟩
  have hg : g t = a := by change (2 - 1) * a = a; ring
  have hm : g t ∈ closure ((fun k : C(Icc (1 : ℝ) 2, ℝ)₀ => k t) '' range L) :=
    image_closure_subset_closure_image (continuous_eval_const t) ⟨g, hd g, rfl⟩
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hm ε hε
  rw [dist_comm, Real.dist_eq, hg] at h
  exact ⟨f, by simpa only [hL] using h⟩

end WeightedRiemannLiouvilleTest
