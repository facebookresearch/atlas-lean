/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ExpressionProgramHDP

/-!
# Tests of the expression program hierarchy

A one-program, one-label model realises every conditional distribution, including with empty bags.
-/

open MeasureTheory ProbabilityTheory Domains.Biology.Omics

namespace ExpressionProgramHDPTest

private theorem unitDP (a : ℝ) (ha : 0 < a) :
    dirichletProcess a ha (Measure.dirac ()) = Measure.dirac (Measure.dirac ()) := by
  have h := (StickBreakingProcess.isDirichlet_sethuraman a ha
    (Measure.dirac ())).ae_isProbabilityMeasure_G
  rw [dirichletProcess]
  refine (Measure.map_congr (g := fun _ ↦ Measure.dirac ()) ?_).trans ?_
  · filter_upwards [h] with p hp
    change IsProbabilityMeasure (stickBreakingMeasure p.1 p.2) at hp
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, hp.measure_univ, measure_univ]
  · rw [Measure.map_const, measure_univ, one_smul]

private theorem constantStep {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
    (x : A) (y : C) :
    ∃ κ : Kernel A C, IsMarkovKernel κ ∧
      HasCondDistrib (fun _ ↦ y) (fun _ ↦ x) κ (Measure.dirac ()) ∧
      ∀ᵐ _ ∂Measure.dirac (), κ x = Measure.dirac y := by
  refine ⟨Kernel.const A (Measure.dirac y), inferInstance, ⟨measurable_const.aemeasurable, ?_⟩,
    ae_of_all _ fun _ ↦ rfl⟩
  rw [Measure.compProd_const, Measure.map_const, Measure.map_const, measure_univ, one_smul,
    one_smul, Measure.dirac_prod_dirac]

example {D : ℕ} (n : Fin D → ℕ) :
    IsExpressionProgramHDP (Measure.dirac ()) n 1 2 3 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Measure.dirac ()) (Measure.dirac ())
      (Kernel.const Unit (Measure.dirac ())) (fun _ ↦ Measure.dirac ())
      (fun _ ↦ Measure.dirac ()) (fun _ _ ↦ ()) (fun _ _ ↦ Measure.dirac ())
      (fun _ _ ↦ Measure.dirac ()) (fun _ _ ↦ ()) (fun _ _ ↦ ()) := by
  unfold IsExpressionProgramHDP
  simp only [unitDP, Measure.dirac_prod_dirac, Kernel.const_apply, Measure.infinitePi_dirac]
  refine ⟨inferInstance, inferInstance, ⟨measurable_const.aemeasurable, ?_⟩, constantStep _ _,
    constantStep _ _, constantStep _ _, constantStep _ _, constantStep _ _⟩
  rw [Measure.map_const, measure_univ, one_smul]

end ExpressionProgramHDPTest
