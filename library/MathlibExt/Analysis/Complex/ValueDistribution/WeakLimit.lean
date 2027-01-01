/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Weak limits of bounded sequences of square-integrable functions

A sequence of functions bounded in `L²` converges weakly along any ultrafilter.
-/

public section

open Filter Topology MeasureTheory

namespace ValueDistribution

/-- For every sequence of square-integrable functions with bounded `L²` norms and every ultrafilter
on `ℕ` there is a square-integrable function to which the sequence converges weakly in `L²` along
the ultrafilter. -/
theorem exists_memLp_tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {C : ℝ} (hC : ∀ n, ∫ x, f n x ^ 2 ∂μ ≤ C)
    (l : Ultrafilter ℕ) :
    ∃ g : α → ℝ, MemLp g 2 μ ∧ ∀ φ : α → ℝ, MemLp φ 2 μ →
      Tendsto (fun n ↦ ∫ x, φ x * f n x ∂μ) l (𝓝 (∫ x, φ x * g x ∂μ)) := by
  let x : ℕ → Lp ℝ 2 μ := fun n ↦ (hf n).toLp (f n)
  have hinner (φ : α → ℝ) (hφ : MemLp φ 2 μ) (y : Lp ℝ 2 μ) :
      inner ℝ y (hφ.toLp φ) = ∫ a, φ a * y a ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with a ha
    rw [ha]
    simp
  have hx (n : ℕ) (φ : α → ℝ) (hφ : MemLp φ 2 μ) :
      inner ℝ (x n) (hφ.toLp φ) = ∫ a, φ a * f n a ∂μ := by
    rw [hinner φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp] with a ha
    rw [ha]
  have hnorm (n : ℕ) : ‖x n‖ ≤ √(max C 0) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖x n‖ ^ 2 = ∫ a, f n a ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, hx n (f n) (hf n)]
      simp only [sq]
    rw [h1]
    exact (hC n).trans (le_max_left _ _)
  let ψ : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun n ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (x n))
  have hψ : ∀ n, ψ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (√(max C 0)) := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ]
    simpa using hnorm n
  have hcomp := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (Lp ℝ 2 μ)) (√(max C 0))
  obtain ⟨Ψ, -, hΨ⟩ := hcomp.ultrafilter_le_nhds (l.map ψ) (by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' hψ))
  set g : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual Ψ) with hg
  refine ⟨g, Lp.memLp g, fun φ hφ ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ ψ n (hφ.toLp φ)) l (𝓝 (Ψ (hφ.toLp φ))) :=
    ((WeakDual.eval_continuous (hφ.toLp φ)).tendsto Ψ).comp hΨ
  have h2 : Ψ (hφ.toLp φ) = ∫ a, φ a * g a ∂μ := by
    rw [← hinner φ hφ g, hg, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← h2]
  refine h1.congr fun n ↦ ?_
  rw [← hx n φ hφ]
  rfl

end ValueDistribution
