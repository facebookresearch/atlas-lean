/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Prefixes

open ProbabilityTheory ProbabilityTheory.SizeDependentBranching

example {Λ : ℕ → ℕ → ℕ → NNReal} {ρ : ℕ → NNReal} {T : ℕ → Steps → NNReal}
    (h : IsGeneralizedLogistic Λ ρ T) (κ : ℕ) :
    Measurable fun ω ↦ sampleTreeProb (m := 1) (r := 0) (population (Λ κ) ω) (T κ ω)
      (fun _ ↦ 0) (fun _ ↦ ⊤) :=
  measurable_sampleTreeProb _ (h.measurable_samplingTime κ) _ _

example (u : List ℕ) (j : ℕ) : (replace {u} u j).card = j := by
  rw [card_replace (by simp [IsAntichain]) (Finset.mem_singleton_self _)]
  simp

example {A : Finset (List ℕ)} (h : IsAntichain (@List.IsPrefix ℕ) ↑A) {u : List ℕ} (hu : u ∈ A) :
    IsAntichain (@List.IsPrefix ℕ) ↑(replace A u 0) ∧ (replace A u 1).card = A.card := by
  refine ⟨isAntichain_replace h hu 0, ?_⟩
  rw [card_replace h hu, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, hu⟩)]
