/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DirectionalTestCones
import MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Archimedean

open Set Metric DirectionalTestCones
open MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuityWanted

private noncomputable def ratio (p : ℝ × ℝ) : ℝ := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

private theorem ratio_scale (t : ℝ) (ht : t ≠ 0) (v : ℝ × ℝ) : ratio (t • v) = ratio v := by
  change (t * v.1) * (t * v.2) / ((t * v.1)^2 + (t * v.2)^2) = _
  rw [show (t * v.1) * (t * v.2) = t ^ 2 * (v.1 * v.2) by ring,
    show (t * v.1)^2 + (t * v.2)^2 = t^2 * (v.1^2 + v.2^2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ht)

-- Jiří Lebl, Basic Analysis II, v6.3, §8.3, Exercise 8.3.5(a,b), p. 43, https://www.jirka.org/ra/.
-- Both partial derivatives exist at every point, but the ratio (zero at the origin) is not
-- continuous there. The non-continuity conclusion reuses the existing result for this function.
example : (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t => ratio (t, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun t => ratio (p.1, t)) p.2) ∧ ¬ ContinuousAt ratio 0 := by
  constructor
  · intro p; by_cases hp : p = 0
    · subst p; simp [ratio]
    · have h : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := fun he =>
        hp (Prod.ext (sq_add_sq_eq_zero.mp he).1 (sq_add_sq_eq_zero.mp he).2)
      constructor <;> unfold ratio <;> dsimp only <;> fun_prop (disch := exact h)
  · exact (continuousOn_compl_and_not_continuousAt_mul_div_sq_add_sq ratio
        ⟨fun _ _ => rfl, by norm_num [ratio]⟩).2

-- The ratio has a line derivative exactly on the coordinate axes, where it must be zero.
example (v : ℝ × ℝ) (b : ℝ) : HasLineDerivAt ℝ ratio b 0 v ↔
    (v.1 = 0 ∨ v.2 = 0) ∧ b = 0 := by
  rw [line_iff ratio_scale]
  by_cases h : v.1 ^ 2 + v.2 ^ 2 = 0
  · obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.mp h; simp [ratio, hx, hy]
  · simp [ratio, mul_eq_zero, div_eq_zero_iff, h]

-- In the maximum-norm plane the cone consisting of the horizontal axis gives a bounded
-- witness: it passes every horizontal line test but fails the vertical one.
example : let C := {p : ℝ × ℝ | p.2 = 0}
    let f (p : ℝ × ℝ) := infDist p C / ‖p‖
    HasLineDerivAt ℝ f 0 0 (1, 0) ∧ ¬ LineDifferentiableAt ℝ f 0 (0, 1) := by
  intro C f
  obtain ⟨_, _, hs, hd⟩ := distance_profile (C := C) (isClosed_eq continuous_snd continuous_const)
    (show (0 : ℝ × ℝ) ∈ C from rfl) (fun t x hx => by change t * x.2 = 0; rw [hx, mul_zero])
  have h := (hd (1, 0)).mpr (by rfl)
  have he := ((line_iff hs (1, 0) _).mp h.hasLineDerivAt).1
  exact ⟨(line_iff hs _ _).mpr ⟨he, rfl⟩, fun h => one_ne_zero ((hd _).mp h)⟩

-- Countably many probes suffice: the rational coordinate vectors are already dense.
example {f : ℝ × ℝ → ℝ} (hc : ContinuousOn f {0}ᶜ)
    (hs : ∀ t : ℝ, t ≠ 0 → ∀ x, f (t • x) = f x)
    (hd : ∀ a b : ℚ, LineDifferentiableAt ℝ f 0 (a, b)) : ContinuousAt f 0 := by
  let S := range fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))
  have dense : Dense S := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast
  apply (determining_iff S).mpr (dense.mono (fun v hv => Or.inr ⟨v, hv, 1, one_smul _ _⟩)) f hc hs
  rintro _ ⟨p, rfl⟩; exact hd ..

-- A determining family on the real line cannot be empty.
example : ¬ (∀ f : ℝ → ℝ, ContinuousOn f {0}ᶜ → (∀ t : ℝ, t ≠ 0 → ∀ x, f (t • x) = f x) →
    (∀ v ∈ (∅ : Set ℝ), LineDifferentiableAt ℝ f 0 v) → ContinuousAt f 0) := by
  intro h
  have h1 := (determining_iff (∅ : Set ℝ)).mp h 1
  simp at h1
