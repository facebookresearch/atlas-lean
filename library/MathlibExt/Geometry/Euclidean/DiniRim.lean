/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # The helical rim of a Dini surface -/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace DiniRim

local notation "Space" => ℝ × ℝ × ℝ

/-- For real `a`, the Dini rim sends an angle `u` to `(cos u, sin u, a * u)`. -/
@[expose] public def rim (a u : ℝ) : Space := (Real.cos u, Real.sin u, a * u)

private def straighten (a : ℝ) (ha : 0 < a) : Space ≃ₜ Space where
  toFun p := (p.2.2 / a, p.1 - Real.cos (p.2.2 / a), p.2.1 - Real.sin (p.2.2 / a))
  invFun p := (p.2.1 + Real.cos p.1, p.2.2 + Real.sin p.1, a * p.1)
  left_inv p := by simp [← mul_div_assoc, ha.ne']
  right_inv p := by simp [ha.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- For `a > 0`, the helix `u ↦ (cos u, sin u, a * u)` has closed image in real three-space
and is a smooth embedding of the real line. Its image is a one-dimensional smooth submanifold
with the subspace topology.

Source: [F. Paulin, *Introduction topologique à la géométrie* (2025–26 edition, §9.2.5,
worked solution to the 2025 final examination, Exercise III (1),
p. 434)][paulin2025geometrie] (not read; unverified). -/
public theorem closed_rim (a : ℝ) (ha : 0 < a) :
    IsClosed (range (rim a)) ∧ IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, Space) ∞ (rim a) := by
  have h : Function.LeftInverse (fun p : Space ↦ p.2.2 / a) (rim a) :=
    fun u ↦ mul_div_cancel_left₀ u ha.ne'
  have he := h.isClosedEmbedding (by fun_prop) (by unfold rim; fun_prop)
  refine ⟨he.isClosed_range, ⟨?_, he.isEmbedding⟩⟩
  -- In a single ambient chart the entire rim is the first coordinate axis.
  let e := (straighten a ha).toOpenPartialHomeomorph
  have hf : ContDiff ℝ ∞ (straighten a ha) := by
    change ContDiff ℝ ∞ (fun p : Space ↦
      (p.2.2 / a, p.1 - Real.cos (p.2.2 / a), p.2.1 - Real.sin (p.2.2 / a)))
    fun_prop
  have hi : ContDiff ℝ ∞ (straighten a ha).symm := by
    change ContDiff ℝ ∞ (fun p : Space ↦ (p.2.1 + Real.cos p.1, p.2.2 + Real.sin p.1, a * p.1))
    fun_prop
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space) ∞ Space :=
    e.mem_maximalAtlas_of_contMDiffOn hf.contMDiff.contMDiffOn hi.contMDiff.contMDiffOn
  apply IsImmersionOfComplement.isImmersion (F := ℝ × ℝ)
  intro t
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ Space)
    (OpenPartialHomeomorph.refl ℝ) e (by trivial) (by trivial) ?_ hm (by intro _ _; trivial) ?_
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn <;> exact contMDiff_id.contMDiffOn
  · intro u _
    change (a * u / a, Real.cos u - Real.cos (a * u / a), Real.sin u - Real.sin (a * u / a)) =
      (u, 0, 0)
    rw [mul_div_cancel_left₀ u ha.ne', sub_self, sub_self]

end DiniRim
