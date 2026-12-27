/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EnsembleOptimalControlGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Tests for the dose derivative of the ensemble cost -/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.EnsembleOptimalControl
open WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

namespace DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlGradient

private def clone : Params 1 where
  r := 1
  K := 2
  dI := 1
  dT := 0
  A := 0
  AI := 0
  f := 1
  N₀ := 1

private lemma admissible : clone.IsAdmissible 2 2 := by
  norm_num [Params.IsAdmissible, clone, IsSwitchingMatrix, Fin.sum_univ_one]

private noncomputable def law : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩

private lemma family : IsContinuousFamily (fun _ : Unit => clone) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact continuous_const

private lemma zero_dose : (0 : ℝ → ℝ) ∈ admissibleDoses 1 1 :=
  ⟨memLp_const (0 : ℝ), Filter.Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩⟩

-- The base dose is at the lower boundary. Positive ε gives a negative dose, but the
-- derivative is still two-sided. A point mass removes the parameter integral.
example {g : ℝ → Fin 1 → ℝ}
    (hg : IsAdjoint 1 clone 1 (fun x => x ^ 2) 0 (trajectory 1 clone 1 0) g) :
    HasDerivAt (fun ε : ℝ => ensembleCost (Measure.dirac ()) (fun _ => clone) 1 1
      (fun x => x ^ 2) (fun _ => -ε))
      (-(∫ t in (0 : ℝ)..1, g t 0 * controlField 1 clone (trajectory 1 clone 1 0 t) 0)) 0 := by
  have h := hasDerivAt_ensembleCost family (by norm_num : (0 : ℝ) < 2) (fun _ => admissible)
    zero_lt_one zero_lt_one (ℓ := fun x : ℝ => x ^ 2) (by fun_prop) (fun x => sq_nonneg x)
    law zero_dose (δ := fun _ => -1) (memLp_const _) (g := fun _ => g) (fun _ => hg)
  have dose (ε : ℝ) : (0 : ℝ → ℝ) + ε • (fun _ => (-1 : ℝ)) = fun _ => -ε := by
    funext t
    simp
  simpa only [dose, law, ProbabilityMeasure.coe_mk, switchingFunction, integral_dirac,
    Fin.sum_univ_one, mul_neg_one, intervalIntegral.integral_neg] using h

-- A constant penalty admits the zero adjoint for any state. This exercises the theorem
-- without assuming a forward solution, an adjoint witness, or boundedness of the direction.
example (δ : ℝ → ℝ) (hδ : MemLp δ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    HasDerivAt (fun ε : ℝ => ensembleCost (Measure.dirac ()) (fun _ => clone) 1 1
      (fun _ => 2) (ε • δ)) 0 0 := by
  have hg : IsAdjoint 1 clone 1 (fun _ => 2) 0 (trajectory 1 clone 1 0) 0 := by
    intro i
    simp [adjointRHS]
  have h := hasDerivAt_ensembleCost family (by norm_num : (0 : ℝ) < 2) (fun _ => admissible)
    zero_lt_one zero_lt_one contDiff_const (fun _ => by norm_num : ∀ _ : ℝ, (0 : ℝ) ≤ 2)
    law zero_dose hδ (g := fun _ => 0) (fun _ => hg)
  simpa [law, switchingFunction] using h

end DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlGradient
