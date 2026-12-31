/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VagueConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Topology
open WantedExt.MeasureTheory.VagueConvergenceWanted

namespace MathlibExtTest.MeasureTheory.VagueConvergence

-- Direct unfolding of the defining equivalence in any dimension `n`.
example (n : ℕ) (μs : ℕ → Measure (Fin n → ℝ)) (μ : Measure (Fin n → ℝ)) :
    (VagueConvergence n).val μs μ ↔
      (∀ j, (μs j).Regular) ∧ μ.Regular ∧
      ∀ f : (Fin n → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ x, f x ∂(μs j)) atTop (𝓝 (∫ x, f x ∂μ)) :=
  (VagueConvergence n).property μs μ

-- Constant sequence of zero measures converges vaguely to zero in any dimension.
example (n : ℕ) : (VagueConvergence n).val (fun _ => 0) 0 := by
  refine ((VagueConvergence n).property _ _).mpr ⟨fun _ => inferInstance, inferInstance, ?_⟩
  intro f _ _
  simp only [integral_zero_measure]
  exact tendsto_const_nhds

-- Dirac masses at a convergent sequence of points converge vaguely to the limit Dirac mass.
example (n : ℕ) {x : ℕ → Fin n → ℝ} {y : Fin n → ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    (VagueConvergence n).val (fun j => Measure.dirac (x j)) (Measure.dirac y) := by
  refine ((VagueConvergence n).property _ _).mpr ⟨fun _ => inferInstance, inferInstance, ?_⟩
  intro f hf _
  simp_rw [integral_dirac' f _ hf.stronglyMeasurable]
  exact (hf.tendsto y).comp hx

-- Escaping Dirac masses on `ℝ` do not converge vaguely to the Dirac mass at `0`.
example : ¬ (VagueConvergence 1).val
    (fun j => Measure.dirac (fun _ : Fin 1 => (j : ℝ))) (Measure.dirac 0) := by
  intro h
  have hconv := (((VagueConvergence 1).property _ _).mp h).2.2
  let f : (Fin 1 → ℝ) → ℝ := fun x => max 0 (1 - |x 0|)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_apply 0)))
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := fun _ : Fin 1 => (-1 : ℝ)) (b := fun _ : Fin 1 => (1 : ℝ))) ?_
    intro x hx
    have hpos : 0 < 1 - |x 0| := by
      by_contra hle
      exact hx (by simp [f, max_eq_left (not_lt.mp hle)])
    have habs : -1 ≤ x 0 ∧ x 0 ≤ 1 := abs_le.mp (by linarith)
    exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact habs.1,
      fun i => by rw [Subsingleton.elim i 0]; exact habs.2⟩
  have hlim := hconv f hf_cont hf_supp
  simp_rw [integral_dirac' f _ hf_cont.stronglyMeasurable] at hlim
  have hf0 : f 0 = 1 := by simp [f]
  have hfj : ∀ᶠ j : ℕ in atTop, f (fun _ => (j : ℝ)) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have habs : 1 - |(j : ℝ)| ≤ 0 := by rw [abs_of_nonneg (by positivity)]; linarith
    simp [f, max_eq_left habs]
  have hzero : Tendsto (fun j : ℕ => f (fun _ => (j : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hfj.mono fun j hj => hj.symm)
  rw [hf0] at hlim
  have : (1 : ℝ) = 0 := tendsto_nhds_unique hlim hzero
  norm_num at this

end MathlibExtTest.MeasureTheory.VagueConvergence
