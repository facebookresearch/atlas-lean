/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SmoothStrongConvexClass
import Mathlib.Tactic.NormNum

/-! # Tests for the smooth strongly convex function class -/

namespace MathlibExtTest.Analysis.Convex.SmoothStrongConvexClass

open MathlibExt.Analysis.Convex Set

private noncomputable def pointIndicator (x : ℝ) : WithTop ℝ :=
  if x = 0 then (0 : ℝ) else ⊤

private lemma pointIndicator_epigraph (μ : ℝ) :
    {p : ℝ × ℝ | pointIndicator p.1 ≤ ((p.2 + μ / 2 * ‖p.1‖ ^ 2 : ℝ) : WithTop ℝ)} =
      ({0} : Set ℝ) ×ˢ Ici 0 := by
  ext ⟨x, t⟩
  by_cases hx : x = 0
  · subst x
    simp [pointIndicator]
  · change pointIndicator x ≤ ((t + μ / 2 * ‖x‖ ^ 2 : ℝ) : WithTop ℝ) ↔ x = 0 ∧ 0 ≤ t
    simp only [pointIndicator, hx, ite_false, WithTop.not_top_le_coe, false_and]

example : IsSmoothStronglyConvex 1 ⊤ pointIndicator := by
  have hclosed : IsClosed {p : ℝ × ℝ | pointIndicator p.1 ≤ (p.2 : WithTop ℝ)} := by
    rw [show {p : ℝ × ℝ | pointIndicator p.1 ≤ (p.2 : WithTop ℝ)} =
        {p : ℝ × ℝ | pointIndicator p.1 ≤ ((p.2 + 0 / 2 * ‖p.1‖ ^ 2 : ℝ) : WithTop ℝ)} by simp,
      pointIndicator_epigraph]
    exact isClosed_singleton.prod isClosed_Ici
  refine ⟨by norm_num, WithTop.coe_lt_top _, ⟨0, ?_⟩, hclosed, ?_, Or.inl rfl⟩
  · simp [pointIndicator]
  · rw [pointIndicator_epigraph]
    exact (convex_singleton (0 : ℝ)).prod (convex_Ici (0 : ℝ))

example : ¬ IsSmoothStronglyConvex 0 (1 : WithTop ℝ) pointIndicator := by
  intro h
  rcases h.2.2.2.2.2 with htop | ⟨_, _, hfinite, _, _⟩
  · simp at htop
  · have h₁ := hfinite 1
    simp [pointIndicator] at h₁

example : IsSmoothStronglyConvex 0 (1 : WithTop ℝ) (fun _ : ℝ => (0 : WithTop ℝ)) := by
  have hep : {p : ℝ × ℝ | (0 : WithTop ℝ) ≤ (p.2 : WithTop ℝ)} = univ ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp
  refine ⟨le_rfl, by norm_num, ⟨0, by simp⟩, ?_, ?_, Or.inr ⟨1, ?_, ?_, ?_, ?_⟩⟩
  · rw [hep]
    exact isClosed_univ.prod isClosed_Ici
  · simp only [zero_div, zero_mul, add_zero, hep]
    exact convex_univ.prod (convex_Ici (0 : ℝ))
  · simp
  · intro x
    simp
  · simp
  · simpa only [WithTop.untopD_zero, gradient_fun_const'] using
      (LipschitzWith.const (α := ℝ) (0 : ℝ)).weaken (show (0 : NNReal) ≤ 1 by simp)

end MathlibExtTest.Analysis.Convex.SmoothStrongConvexClass
