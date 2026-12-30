/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent

open MeasureTheory ProbabilityTheory ProbabilityTheory.SizeDependentBranching Filter Topology
open WantedExt.Probability.BranchingProcess.GeneralizedLogisticCoalescentWanted
open scoped NNReal

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T)

include h

-- At the founding observation the product over time intervals is empty.
example (t : Fin 1 → ℝ≥0) (ht : t 0 = 0)
    (γ : Fin 1 → Finpartition (Finset.univ : Finset (Fin 1))) (hγ : γ 0 = ⊤) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (population (Λ κ) ω) (T κ ω) t γ
        ∂(stepLaw (Λ κ))[|{ω | 1 ≤ size (Λ κ) ω (T κ ω)}])
      atTop (𝓝 (limitTreeProb ρ t γ)) :=
  tendsto_sampleTreeProb_limitTreeProb h one_pos ht
    (fun _ _ hij ↦ by omega) hγ (fun i ↦ Fin.elim0 i)

-- Two samples may separate by the next observation.
example (t : Fin 2 → ℝ≥0) (ht : t 0 = 0) (hs : StrictMono t)
    (γ : Fin 2 → Finpartition (Finset.univ : Finset (Fin 2))) (hγ : γ 0 = ⊤) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (population (Λ κ) ω) (T κ ω) t γ
        ∂(stepLaw (Λ κ))[|{ω | 2 ≤ size (Λ κ) ω (T κ ω)}])
      atTop (𝓝 (limitTreeProb ρ t γ)) := by
  apply tendsto_sampleTreeProb_limitTreeProb h (by decide) ht hs hγ
  intro i
  rw [show i.castSucc = 0 by apply Fin.ext; simp, hγ]
  exact le_top
