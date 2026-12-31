/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.InputToStateStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory InnerProductSpace WantedExt.Physics

namespace MathlibExtTest.Analysis.ODE.InputToStateStability

section Consequences

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0)

include hf hf0

-- A smooth certificate can serve both inequalities at once.
example (h : IsInputToStateStable f) :
    ∃ V, IsISSLyapunov f V ∧ IsISSLyapunovDiss f V := by
  obtain ⟨h₁, h₂⟩ := input_to_state_stable_iff_iss_lyapunov f hf hf0
  obtain ⟨V, hV⟩ := h₁.mp h
  exact ⟨V, hV, (h₂ V).mp hV⟩

-- Dissipation gives global existence even for an input which is only essentially bounded.
example {V : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsISSLyapunovDiss f V)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (hd : MemLp d ⊤ (volume.restrict (Ici 0))) :
    ∃ x, IsCaratheodorySolution f x₀ d x := by
  obtain ⟨h₁, h₂⟩ := input_to_state_stable_iff_iss_lyapunov f hf hf0
  obtain ⟨_, _, _, _, hsol⟩ := h₁.mpr ⟨V, (h₂ V).mpr h⟩
  exact (hsol x₀ d hd).1

end Consequences

-- The linear system ẋ = d - x has quadratic energy, also in dimension zero.
private theorem stable_linear (n : ℕ) :
    IsInputToStateStable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      z.2 - z.1) := by
  let f := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => z.2 - z.1
  let V := fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2
  have hs : IsClassKInf (fun r : ℝ => r ^ 2) := by
    refine ⟨⟨(continuous_id.pow 2).continuousOn, ?_, by simp, fun _ _ => sq_nonneg _⟩,
      tendsto_pow_atTop (by norm_num)⟩
    intro r hr s hs hrs
    exact pow_lt_pow_left₀ hrs hr (by norm_num)
  have hV : IsISSLyapunovDiss f V := by
    refine ⟨contDiff_norm_sq ℝ, fun _ => sq_nonneg _, _, _, _, _, hs, hs, hs, hs.1,
      fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    intro x d
    unfold f V
    rw [inner_gradient_left, fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply,
      two_smul, inner_sub_right, real_inner_self_eq_norm_sq]
    have h := sq_nonneg ‖x - d‖
    rw [norm_sub_sq_real] at h
    linarith only [h]
  obtain ⟨h₁, h₂⟩ := input_to_state_stable_iff_iss_lyapunov f
    (contDiff_snd.sub contDiff_fst) (by simp [f])
  exact h₁.mpr ⟨V, (h₂ V).mpr hV⟩

-- A change at one instant, even at release, leaves every solution from zero at zero.
example {n : ℕ} (τ : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    let d : ℝ → EuclideanSpace ℝ (Fin n) := fun t => if t = τ then a else 0
    (∃ x, IsCaratheodorySolution (fun z => z.2 - z.1) 0 d x) ∧
    ∀ x, IsCaratheodorySolution (fun z => z.2 - z.1) 0 d x → ∀ t ∈ Ici 0, x t = 0 := by
  intro d
  have hzero : d =ᵐ[volume.restrict (Ici 0)] (0 : ℝ → EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne τ)] with t ht
    simp [d, ht]
  have hd : MemLp d ⊤ (volume.restrict (Ici 0)) := MemLp.ae_eq hzero.symm MemLp.zero
  obtain ⟨β, γ, hβ, hγ, hsol⟩ := stable_linear n
  obtain ⟨hex, hest⟩ := hsol 0 d hd
  refine ⟨hex, fun x hx t ht => norm_le_zero_iff.mp ?_⟩
  simpa only [norm_zero, (hβ.1 t ht).2.2.1, eLpNorm_congr_ae hzero, eLpNorm_zero,
    ENNReal.toReal_zero, hγ.2.2.1, add_zero] using hest x hx t ht

end MathlibExtTest.Analysis.ODE.InputToStateStability
