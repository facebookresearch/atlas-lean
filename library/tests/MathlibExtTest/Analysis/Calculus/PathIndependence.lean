/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PathIndependence

open Set

/-- The constant one-form on the real line, the derivative of the identity. -/
local notation "ω₁" => fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ

-- A segment is piecewise C¹, so the constant form is integrable along it.
example : CurveIntegrable ω₁ (Path.segment (0 : ℝ) 1) :=
  curveIntegrable_of_isPiecewiseC1 (Path.isPiecewiseC1_segment _ _) (subset_univ _)
    continuousOn_const

-- The constant form is exact with potential the identity, so its integral is the displacement.
example : curveIntegral ω₁ (Path.segment (0 : ℝ) 1) = 1 :=
  (curveIntegral_eq_sub_of_isPiecewiseC1 (Path.isPiecewiseC1_segment (0 : ℝ) 1)
    (subset_univ _) continuousOn_const (F := id) (fun x _ ↦ hasFDerivAt_id x)).trans (by norm_num)

-- Any two points of the line are joined by a piecewise C¹ path, also when they coincide.
example (a : ℝ) : ∃ γ : Path a a, γ.IsPiecewiseC1 ∧ range γ ⊆ univ :=
  exists_isPiecewiseC1_path_of_isPreconnected isOpen_univ isPreconnected_univ (mem_univ a)
    (mem_univ a)

-- A potential gives path independence.
example {x y : ℝ} (p q : Path x y) (hp : p.IsPiecewiseC1) (hq : q.IsPiecewiseC1) :
    curveIntegral ω₁ p = curveIntegral ω₁ q :=
  (pathIndependent_iff_exists_potential isOpen_univ isPreconnected_univ continuousOn_const).mpr
    ⟨id, contDiffOn_id, fun x _ ↦ hasFDerivAt_id x⟩ p q hp hq (subset_univ _) (subset_univ _)

-- Path independence gives a potential.
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F univ ∧
    ∀ x ∈ univ, HasFDerivAt F (ContinuousLinearMap.id ℝ ℝ) x :=
  (pathIndependent_iff_exists_potential isOpen_univ isPreconnected_univ continuousOn_const).mp
    fun _ _ _ _ hp hq _ _ ↦
      (curveIntegral_eq_sub_of_isPiecewiseC1 hp (subset_univ _) continuousOn_const (F := id)
        (fun x _ ↦ hasFDerivAt_id x)).trans
      (curveIntegral_eq_sub_of_isPiecewiseC1 hq (subset_univ _) continuousOn_const (F := id)
        (fun x _ ↦ hasFDerivAt_id x)).symm

-- A potential makes integrals around closed paths vanish.
example {x : ℝ} (p : Path x x) (hp : p.IsPiecewiseC1) : curveIntegral ω₁ p = 0 :=
  (closed_path_integrals_zero_iff_exists_potential isOpen_univ isPreconnected_univ
    continuousOn_const).mpr ⟨id, contDiffOn_id, fun x _ ↦ hasFDerivAt_id x⟩ p hp (subset_univ _)

-- Vanishing closed-path integrals give a potential.
example : ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F univ ∧
    ∀ x ∈ univ, HasFDerivAt F (ContinuousLinearMap.id ℝ ℝ) x :=
  (closed_path_integrals_zero_iff_exists_potential isOpen_univ isPreconnected_univ
    continuousOn_const).mp fun _ p hp _ ↦ by
      simpa using curveIntegral_eq_sub_of_isPiecewiseC1 hp (subset_univ _) continuousOn_const
        (F := id) (fun x _ ↦ hasFDerivAt_id x)
