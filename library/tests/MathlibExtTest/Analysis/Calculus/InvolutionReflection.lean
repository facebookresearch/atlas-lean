/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.InvolutionReflection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Function Set Filter Real
open scoped Topology NNReal

-- Jiří Lebl, Basic Analysis I, v6.3, §4.1, Exercise 4.1.10, p. 160: assuming both derivatives
-- exist, differentiate the inverse identity on the interval. Unique differentiation allows
-- the same proof at a one-sided endpoint of a nondegenerate interval.
example {I J : Set ℝ} {c a b : ℝ} {f g : ℝ → ℝ} (hc : c ∈ I) (hu : UniqueDiffWithinAt ℝ I c)
    (hm : MapsTo f I J) (hi : ∀ x ∈ I, g (f x) = x) (ha : a ≠ 0)
    (hf : HasDerivWithinAt f a I c) (hg : HasDerivWithinAt g b J (f c)) : b = a⁻¹ := by
  have h : HasDerivWithinAt id (b*a) I c := (hg.comp c hf hm).congr
    (fun x hx => (hi x hx).symm) (hi c hc).symm
  rw [← one_div]; apply (eq_div_iff ha).mpr
  exact (h.derivWithin hu).symm.trans ((hasDerivWithinAt_id c I).derivWithin hu)

private noncomputable def kink (x : ℝ) : ℝ := if 0 ≤ x then -4*x else -x/4

private lemma kink_anti : Antitone kink := by
  intro x y h; unfold kink; split_ifs <;> linarith

private lemma kink_inv : Involutive kink := by
  intro x; unfold kink; split_ifs <;> linarith

private lemma kink_bound (x y : ℝ) : dist (kink x) (kink y) ≤ 4 * dist x y := by
  wlog h : y ≤ x generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge h)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (kink_anti h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  unfold kink; split_ifs <;> linarith

-- The kink is not differentiable at its fixed point. Its canonical coordinate still
-- conjugates it at every x, and the inverse coordinate has derivative 1/5 at h(1)=5.
example : ∃ h : ℝ ≃o ℝ, Semiconj h kink Neg.neg ∧ LipschitzWith 1 h.symm ∧
    h 1 = 5 ∧ HasDerivAt h.symm (1/5) 5 := by
  obtain ⟨h, he, hs, hl, hd⟩ := exists_involution_reflection_coordinate kink_anti kink_inv
  have h1 : h 1 = 5 := by rw [he]; norm_num [kink]
  have d : HasDerivAt kink (-4) 1 := by
    have e : HasDerivAt (fun x : ℝ => -4*x) (-4) 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).const_mul (-4)
    apply e.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
    simp [kink, le_of_lt (show 0 < x from hx)]
  refine ⟨h, hs, hl, h1, ?_⟩
  have H := hd 1 (-4) d; rw [h1] at H; norm_num at H ⊢; exact H

-- The balanced threshold is attained and sharp: no increasing reflection coordinate can
-- have both Lipschitz constants below two. All D≥2 work, not just D=2.
example {D : ℝ≥0} (hD : 0 < D) :
    (∃ h : ℝ ≃o ℝ, Semiconj h kink Neg.neg ∧ LipschitzWith D h ∧ LipschitzWith D h.symm) ↔
    2 ≤ D := by
  rw [← lipschitz_involution_iff_reflection kink_anti kink_inv hD]
  constructor
  · intro H; have h := H.dist_le_mul 1 0
    norm_num [kink, Real.dist_eq] at h
    change (2:ℝ) ≤ (D:ℝ); nlinarith [D.coe_nonneg]
  · intro hd; apply LipschitzWith.of_dist_le_mul; intro x y
    apply (kink_bound x y).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    change (4:ℝ) ≤ (D:ℝ)^2; have h : (2:ℝ) ≤ (D:ℝ) := hd
    nlinarith [sq_nonneg ((D:ℝ) - 2)]
