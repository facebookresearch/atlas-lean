/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.CellCycleTranslation

open MeasureTheory ProbabilityTheory SystemsBiology
open scoped NNReal ProbabilityTheory

-- Observing a dead transcript at age three does not charge it for all three units of time.
example : ReplicatingCellCycle.translationMark 4 (3, 1) =
    (poissonMeasure 4).map (Prod.mk 0) := by
  change (if _ then _ else _) = _
  norm_num

-- Starting with any invariant mRNA law and exactly three proteins checks the explicit joint
-- transition without supplying a positive-time moment bound or a generator identity.
example (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : c.daughterLaw μ = μ) (s : Set.Ico (0 : ℝ≥0) c.replication) :
    let B := μ.prod (Measure.dirac 3)
    (∫ z, (z.2 : ℝ) ∂c.translationLaw 0 s B) = 3 := by
  intro B
  have hf : B.map Prod.fst = μ := by simp [B, Measure.map_fst_prod]
  have hB : c.daughterLaw (B.map Prod.fst) = B.map Prod.fst := hf ▸ hμ
  have hP : MemLp (fun z : ℕ × ℕ => (z.2 : ℝ)) 2 B :=
    (memLp_dirac (a := 3) (f := fun n : ℕ => (n : ℝ)) (by simp)).comp_measurePreserving
      (measurePreserving_snd (μ := μ) (ν := Measure.dirac 3))
  have hh := (c.joint_translation_before_replication 0 B hB hP s).2.2.1
  have h₀ : (∫ z, (z.2 : ℝ) ∂B) = 3 := by
    have h := (measurePreserving_snd (μ := μ) (ν := Measure.dirac 3)).hasLaw.integral_comp
      (show AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (Measure.dirac 3) by fun_prop)
    simpa [B] using h
  simpa only [Real.toNNReal_coe, NNReal.coe_zero, zero_mul, add_zero, h₀] using hh
