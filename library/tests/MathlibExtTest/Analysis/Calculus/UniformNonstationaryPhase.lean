/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.UniformNonstationaryPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Complex
open scoped ContDiff Topology Interval

-- Use a linear phase of either sign, with no restriction on the frequency.
example {A : ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (h0 : A =ᶠ[𝓝 0] 0) (h1 : A =ᶠ[𝓝 1] 0) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ^ 2 * ‖∫ x in (0 : ℝ)..1, A x * cexp (↑(t*x) * I)‖ ≤ C := by
  obtain ⟨C, h⟩ := intervalIntegral.uniform_nonstationary_phase
    (isCompact_singleton (x := (0 : ℝ))) (a := 0) (b := 1) (A := fun q ↦ A q.2)
    (D := fun _ ↦ 1) (fun _ _ ↦ (hA.comp contDiff_snd).contDiffAt)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ one_ne_zero) (by
      rintro p _ x (rfl | hx)
      · exact h0.comp_tendsto continuousAt_snd
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact h1.comp_tendsto continuousAt_snd) 2
  refine ⟨C, fun t ↦ ?_⟩
  have h' := h 0 (by simp) (t * I) (fun x ↦ cexp (↑(t*x) * I))
    (fun x _ ↦ norm_exp_ofReal_mul_I _) (fun x _ ↦ by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((((hasDerivAt_id' x).const_mul t).ofReal_comp).mul_const I).cexp)
  simpa using h'
