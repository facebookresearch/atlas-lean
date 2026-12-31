/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon
import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.TimeGrid
import Mathlib.Tactic.NormNum

/-! # Aubin–Lions–Simon theorem and concrete time-grid tests -/

open MeasureTheory WantedExt.Analysis.AubinLionsSimonWanted

example
    {X0 X X1 : Type*}
    [NormedAddCommGroup X0] [NormedSpace ℝ X0] [CompleteSpace X0]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X1] [NormedSpace ℝ X1] [CompleteSpace X1]
    (i0 : X0 →L[ℝ] X) (i1 : X →L[ℝ] X1)
    (h0_compact : IsCompactOperator (i0 : X0 → X))
    (h0_inj : Function.Injective i0)
    (h1_inj : Function.Injective i1)
    (T : ℝ) (hT : 0 < T)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (F : Set ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))))
    (D : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      ↥(MeasureTheory.Lp X1 q (volume.restrict (Set.Ioo 0 T))))
    (hF_bdd : Bornology.IsBounded F)
    (hD : ∀ u ∈ F, HasDistributionalTimeDeriv i0 i1 T p q u (D u))
    (hD_bdd : Bornology.IsBounded (D '' F)) :
    (p < ⊤ → IsCompact (closure (ContinuousLinearMap.compLp i0 '' F))) ∧
    (p = ⊤ → 1 < q → ∃ toCont : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      C(Set.Icc 0 T, X),
      (∀ u ∈ F, IsContinuousRepresentative i0 T p u (toCont u)) ∧
      IsCompact (closure (toCont '' F))) :=
  aubin_lions_simon i0 i1 h0_compact h0_inj h1_inj T hT p q F D hF_bdd hD hD_bdd

open AubinLionsSimon in
example : timeGridWidth 2 2 = (2 : ℝ) / 3 := by
  norm_num [timeGridWidth]

open AubinLionsSimon in
example : timeGridPoint 2 2 2 = (4 : ℝ) / 3 := by
  norm_num [timeGridPoint, timeGridWidth]

open AubinLionsSimon in
example : timeGridCell 2 2 (1 : Fin 3) = Set.Ioc ((2 : ℝ) / 3) (4 / 3) := by
  norm_num [timeGridCell, timeGridPoint, timeGridWidth]

open AubinLionsSimon in
example : (⋃ j, timeGridCell 2 2 j) = Set.Ioc 0 2 := by
  exact iUnion_timeGridCell (by norm_num) 2

open AubinLionsSimon in
example : (timePrimitive (fun _ : ℝ => (3 : ℝ)) 2) = 6 := by
  norm_num [timePrimitive, intervalIntegral.integral_const]

open AubinLionsSimon in
example : cellMean (volume.restrict (Set.Ioo (0 : ℝ) 2)) (fun _ => (3 : ℝ)) = 3 := by
  rw [cellMean, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [← measureReal_def, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

open AubinLionsSimon in
example (u : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 2))) :
    restrictToL1 (show volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
      volume.restrict (Set.Ioo (0 : ℝ) 2) from
      Measure.restrict_mono (Set.Ioo_subset_Ioo_right (by norm_num)) le_rfl) u
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] u := by
  exact coeFn_restrictToL1 _ _

open AubinLionsSimon in
example :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 2), t ∈ Set.Ioo (0 : ℝ) 2 →
      cellStep (p := 1) (μ := volume.restrict (Set.Ioo (0 : ℝ) 2))
        (C := fun _ : Unit => Set.Ioo (0 : ℝ) 2) (fun _ => measurableSet_Ioo)
        (fun _ => (3 : ℝ)) t = 3 := by
  filter_upwards [ae_cellStep_eq (p := 1) (μ := volume.restrict (Set.Ioo (0 : ℝ) 2))
    (C := fun _ : Unit => Set.Ioo (0 : ℝ) 2) (fun _ => measurableSet_Ioo)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => (3 : ℝ))] with t ht htC
  exact ht () htC

open AubinLionsSimon in
example : gridAverage 2 (0 : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 2))) = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [norm_zero] using
    norm_gridAverage_le (T := 2) (p := 1) (by norm_num) (by simp) 2
      (0 : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 2)))
