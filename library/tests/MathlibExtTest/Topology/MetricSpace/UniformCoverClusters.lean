/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.UniformCoverClusters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-! # Finite covers of reciprocal sine, a binary wave, and a compact puncture -/

open Set Filter Metric Real Topology

namespace UniformCoverClustersTest

private theorem no_sine_cover (ι : Type*) [Finite ι] :
    ¬ ∃ T : ι → Set ℝ, (⋃ i, T i) = Ioi 0 ∧
      ∀ i, UniformContinuousOn (fun x : ℝ ↦ sin (1 / x)) (T i) := by
  simp only [one_div]
  rw [periodic_inv_uniform_cover_iff (by positivity : 0 < 2 * π) sin_periodic]
  rintro ⟨v, hv⟩
  rw [range_sin] at hv
  exact (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).not_finite ((finite_range v).subset hv)

-- Lebl I v6.3, §3.4, Exercise 3.4.8, p. 143: one piece would give a cover by Unit.
example : ¬ UniformContinuousOn (fun x : ℝ ↦ sin (1 / x)) (Ioi 0) := by
  intro h
  exact no_sine_cover Unit ⟨fun _ ↦ Ioi 0, iUnion_const _, fun _ ↦ h⟩

-- Stronger than the exercise: no number of pieces fixed in advance can work.
example (n : ℕ) : ¬ ∃ T : Fin n → Set ℝ, (⋃ i, T i) = Ioi 0 ∧
    ∀ i, UniformContinuousOn (fun x : ℝ ↦ sin (1 / x)) (T i) := no_sine_cover (Fin n)

private noncomputable def wave (x : ℝ) : ℝ := if 0 < sin x then 1 else 0

private theorem periodic_wave : Function.Periodic wave (2 * π) :=
  sin_periodic.comp (fun y ↦ if 0 < y then (1 : ℝ) else 0)

-- A discontinuous periodic observable with two values: two pieces suffice, one does not.
example : (∃ T : Bool → Set ℝ, (⋃ i, T i) = Ioi 0 ∧
      ∀ i, UniformContinuousOn (fun x : ℝ ↦ wave x⁻¹) (T i)) ∧
    ¬ ∃ T : Unit → Set ℝ, (⋃ i, T i) = Ioi 0 ∧
      ∀ i, UniformContinuousOn (fun x : ℝ ↦ wave x⁻¹) (T i) := by
  simp only [periodic_inv_uniform_cover_iff (by positivity : 0 < 2 * π) periodic_wave]
  constructor
  · refine ⟨fun i ↦ if i then 1 else 0, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    by_cases h : 0 < sin x
    · exact ⟨true, by simp [wave, h]⟩
    · exact ⟨false, by simp [wave, h]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨⟨⟩, h₀⟩ := hv (mem_range_self 0)
    obtain ⟨⟨⟩, h₁⟩ := hv (mem_range_self (π/2))
    norm_num [wave, sin_pi_div_two] at h₀ h₁
    linarith

-- At a compact puncture, two distinct cluster values and no others force exactly two
-- pieces. No restriction on the range away from the puncture is needed.
example {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {f : X → Y} (c : X) (hf : ContinuousOn f {c}ᶜ) {a b : Y} (hab : a ≠ b)
    (h : {y | MapClusterPt y (𝓝[≠] c) f} = {a,b}) :
    (∃ T : Bool → Set X, (⋃ i, T i) = {c}ᶜ ∧ ∀ i, UniformContinuousOn f (T i)) ∧
    ¬ UniformContinuousOn f {c}ᶜ := by
  constructor
  · rw [exists_uniform_cover_puncture_iff c hf, h]
    refine ⟨fun i ↦ if i then a else b, ?_⟩
    rintro y (rfl | hy)
    · exact ⟨true, rfl⟩
    · exact ⟨false, (mem_singleton_iff.mp hy).symm⟩
  · intro hu
    have hT : (⋃ _ : Unit, ({c}ᶜ : Set X)) = {c}ᶜ := iUnion_const _
    obtain ⟨v, hv⟩ := cluster_values_subset_range_of_uniform_cover _ hT.ge (fun _ ↦ hu) c
    rw [h] at hv
    obtain ⟨⟨⟩, ha⟩ := hv (mem_insert a {b})
    obtain ⟨⟨⟩, hb⟩ := hv (mem_insert_of_mem a (mem_singleton b))
    exact hab (ha.symm.trans hb)

-- Without global compactness, even convergence at the puncture need not imply uniform
-- continuity on its complement: x² tends to zero there but grows too quickly at infinity.
example : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ UniformContinuousOn (fun x : ℝ ↦ x ^ 2) {0}ᶜ := by
  have hlim : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  refine ⟨by simpa using hlim.pow 2, ?_⟩
  intro h
  obtain ⟨d, hd, H⟩ := uniformContinuousOn_iff.mp h 1 zero_lt_one
  let t := d / 2
  have ht : 0 < t := half_pos hd
  let x := t⁻¹
  have hx : 0 < x := inv_pos.mpr ht
  have hxt : x * t = 1 := inv_mul_cancel₀ ht.ne'
  have h' := H x hx.ne' (x+t) (add_pos hx ht).ne' (by
    rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos ht]; dsimp [t]; linarith)
  rw [Real.dist_eq, abs_lt] at h'
  nlinarith [h'.1, sq_nonneg t]

end UniformCoverClustersTest
