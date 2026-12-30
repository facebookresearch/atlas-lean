/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Analysis.PDE.HalfLineWaveProfiles
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathlibExtTest.Analysis.PDE.HalfLineWaveProfiles

open Filter Topology Set MetaMathlibExt MathlibExt.Analysis.PDE.HalfLineWave

/-! ### The open quadrant -/

example : (![1, 1] : Fin 2 → ℝ) ∈ openQuadrant := ⟨by simp, by simp⟩

-- The boundary is not in the open quadrant.
example : (![0, 1] : Fin 2 → ℝ) ∉ openQuadrant := fun h => by simpa using h.1

/-! ### The solution `u(x, t) = t`, with initial displacement `0` and velocity `1` -/

-- The partial derivatives of the time coordinate.
private theorem partialDeriv_time (i : Fin 2) (q : Fin 2 → ℝ) :
    partialDeriv (fun p : Fin 2 → ℝ => p 1) i q = if i = 1 then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun p : Fin 2 → ℝ => p 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
  rw [partialDeriv_eq_fderiv_apply _ i q hd]
  have hf : fderiv ℝ (fun p : Fin 2 → ℝ => p 1) q =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).fderiv
  rw [hf]
  fin_cases i <;> simp

private theorem time_solution (c : ℝ) :
    IsHalfLineWaveSolution c (fun p => p 1) (fun _ => 0) (fun _ => 1) := by
  have hpd : ∀ i, partialDeriv (fun p : Fin 2 → ℝ => p 1) i =
      fun _ => if i = 1 then 1 else 0 := fun i => funext (partialDeriv_time i)
  have hpd2 : ∀ i j (q : Fin 2 → ℝ),
      partialDeriv (partialDeriv (fun p : Fin 2 → ℝ => p 1) i) j q = 0 := by
    intro i j q
    rw [hpd i, partialDeriv_eq_fderiv_apply _ j q (differentiableAt_const _)]
    simp
  refine ⟨?_, fun p _ => by rw [hpd2, hpd2, mul_zero], fun q _ => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (by fun_prop : ContDiff ℝ 2 fun p : Fin 2 → ℝ => p 1).contDiffOn
  · exact ⟨q 1, ((continuous_apply 1).tendsto q).mono_left nhdsWithin_le_nhds⟩
  · exact ⟨0, by rw [hpd 0]; simpa using tendsto_const_nhds⟩
  · exact ⟨1, by rw [hpd 1]; simpa using tendsto_const_nhds⟩
  · intro x _
    simpa using ((continuous_apply 1).tendsto (![x, 0] : Fin 2 → ℝ)).mono_left
      (nhdsWithin_le_nhds (s := openQuadrant))
  · intro x _
    rw [hpd 1]
    simpa using tendsto_const_nhds

-- For `u(x, t) = t` the theorem gives the profiles `F(s) = s / (2c)` and `G(s) = -s / (2c)`.
example {c : ℝ} (hc : 0 < c) {F G : ℝ → ℝ} (hFG : IsNormalizedProfilePair c (fun p => p 1) F G)
    {s : ℝ} (hs : 0 < s) : F s = s / (2 * c) ∧ G s = -s / (2 * c) := by
  have h := (initialData_determine_positive_profiles hc (time_solution c)).2.1 F G hFG s hs
  simp only [integral_one, sub_zero, zero_div, zero_add, zero_sub] at h
  constructor
  · rw [h.1]
    ring
  · rw [h.2]
    ring

-- A normalized pair for `u(x, t) = t`: `F(s) = s / (2c)` and `G(η) = -η / (2c)`.
example {c : ℝ} (hc : 0 < c) :
    IsNormalizedProfilePair c (fun p => p 1) (fun s => s / (2 * c)) (fun η => -η / (2 * c)) := by
  refine ⟨fun p _ => by field_simp; ring, ?_⟩
  have h : Continuous fun s : ℝ => s / (2 * c) := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

-- The normalization matters: shifting the profiles by `1` and `-1` keeps the representation of
-- `u(x, t) = t`, but not the normalization `F(0⁺) = G(0)`.
example {c : ℝ} (hc : 0 < c) :
    (∀ p ∈ openQuadrant, (fun p : Fin 2 → ℝ => p 1) p =
        (fun s => s / (2 * c) + 1) (p 0 + c * p 1) + (fun η => -η / (2 * c) - 1) (p 0 - c * p 1)) ∧
      ¬ IsNormalizedProfilePair c (fun p => p 1) (fun s => s / (2 * c) + 1)
        (fun η => -η / (2 * c) - 1) := by
  refine ⟨fun p _ => by field_simp; ring, fun ⟨_, hnorm⟩ => ?_⟩
  have h : Continuous fun s : ℝ => s / (2 * c) + 1 := by fun_prop
  have h1 : Tendsto (fun s : ℝ => s / (2 * c) + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hnorm h1
  norm_num at this

-- The data `0` and `1` do not determine the profile `G` of `u(x, t) = t` at negative arguments.
example {c : ℝ} (hc : 0 < c) : ∃ u' : (Fin 2 → ℝ) → ℝ,
    IsHalfLineWaveSolution c u' (fun _ => 0) (fun _ => 1) ∧
      ∀ F G F' G' : ℝ → ℝ, IsNormalizedProfilePair c (fun p => p 1) F G →
        IsNormalizedProfilePair c u' F' G' → G' (-1) ≠ G (-1) := by
  obtain ⟨u', hu', hne⟩ := (initialData_determine_positive_profiles hc (time_solution c)).2.2
  exact ⟨u', hu', fun F G F' G' hFG hFG' => hne F G F' G' hFG hFG' (-1) (by norm_num)⟩

end MathlibExtTest.Analysis.PDE.HalfLineWaveProfiles
