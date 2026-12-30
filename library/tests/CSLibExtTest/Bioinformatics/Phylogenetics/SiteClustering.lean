/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.SiteClustering
import Mathlib.Tactic.NormNum

/-!
# Tests for site clustering
-/

open Cslib.Bioinformatics.Phylogenetics.SiteClustering
open MeasureTheory ProbabilityTheory

example : statistic {(false, true)} (fun _ : Fin 2 => 1 / 2) (fun _ => 0) = 1 := by
  norm_num [statistic, Fin.sum_univ_two]

example : statistic {(false, true)} (fun _ : Fin 2 => 1 / 2) (fun b => if b then 1 else 0) = -1 := by
  norm_num [statistic, Fin.sum_univ_two]

example : statistic {(false, true), (true, true)} (fun _ : Fin 2 => 1 / 2)
    (fun b => if b then 1 else 0) = 0 := by
  norm_num [statistic, Finset.expect_eq_sum_div_card, Fin.sum_univ_two]

example : statistic {(false, true)} (fun _ : Unit => 1) (fun _ => ()) = 0 := by
  simp [statistic]

example : profile ∅ (fun _ _ : Bool => 2) 0 = 0 := by simp [profile]

example : IsSparse {(false, true)} (fun _ _ => Set.univ : Bool → Bool → Set Bool)
    (fun _ _ => 2) (1 / 2) 1 2 := by
  norm_num [IsSparse, Set.Pairwise]

example : Real.exp (-1 * 2) * (Real.exp (2 * 1 * 1) - 1) ≤
    profile {(false, true)} (fun _ _ => 2) 0 - profile {(false, true)} (fun _ _ => 2) 1 := by
  apply profile_separation <;> norm_num

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    μ[fun _ => statistic {(false, true)} (fun _ : Fin 2 => 1 / 2) (fun _ => 0) |
      MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) inferInstance] =ᵐ[μ]
      fun _ => profile {(false, true)} (fun _ _ => 2) 0 := by
  apply condExp_statistic (σ := fun _ _ => (0 : Fin 2)) (Λ := fun _ => 0)
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · exact measurable_const
  · simp
  · intro p _
    simp only [ite_true, neg_zero, zero_mul, Real.exp_zero, stickyKernel_one, Matrix.one_apply_eq,
      mul_one, condExp_const (measurable_iff_comap_le.mp measurable_const)]
    norm_num [Fin.sum_univ_two]
