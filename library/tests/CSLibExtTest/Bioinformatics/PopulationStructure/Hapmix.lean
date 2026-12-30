/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.PopulationStructure.Hapmix
import Mathlib.Tactic.NormNum

/-! # Tests for the HAPMIX local-ancestry hidden Markov model -/

namespace CSLibExtTest.Bioinformatics.PopulationStructure.Hapmix

open Cslib.Bioinformatics.PopulationStructure.Hapmix
open Cslib.MachineLearning.Sequence.HiddenMarkov
open scoped NNReal unitInterval

-- Panels of one haplotype each: four hidden states, sixteen diploid ones.
private abbrev single : Fin 2 → ℕ+ := fun _ => 1

example : Fintype.card (State single) = 4 := by
  rw [card_state]
  rfl

example : Fintype.card (State single × State single) = 16 := by
  rw [card_diploid_state]
  rfl

-- Without ancestry or copy switch points, the state is kept over every distance.
private def still : Params where
  T := 0
  μ₁ := 0
  p := fun _ => 0
  ρ := fun _ => 0
  θ := fun _ => 0
  θ₃ := 0

example (r : ℝ≥0) (z : State single) : trans still single r z z = 1 := by
  rw [trans_apply, copyTrans_apply]
  simp [still]

-- At distance `0` every state is kept, whatever the parameters.
example (P : Params) (z z' : State single) (h : z' ≠ z) : trans P single 0 z z' = 0 := by
  rw [trans_zero]
  simp [h]

-- The transitions are reversible with respect to `π`, which is therefore stationary.
example (P : Params) (r : ℝ≥0) (z z' : State single) :
    stationary P single z * trans P single r z z' =
      stationary P single z' * trans P single r z' z :=
  stationary_mul_trans r z z'

example (P : Params) (r : ℝ≥0) (z' : State single) :
    ∑ z, stationary P single z * trans P single r z z' = stationary P single z' :=
  sum_stationary_mul_trans r z'

-- Copying the panel of the own ancestry emits the copied allele with probability `1 - θ₁`, and
-- copying the other panel emits the other allele with probability `θ₃`.
example (P : Params) (col : (Σ j : Fin 2, Fin (single j)) → Bool) :
    emitProb P single (0, ⟨0, 0⟩) (col, col ⟨0, 0⟩) = 1 - P.θ 0 := by
  rw [emitProb_apply]
  simp

example (P : Params) (col : (Σ j : Fin 2, Fin (single j)) → Bool) :
    emitProb P single (0, ⟨1, 0⟩) (col, !col ⟨1, 0⟩) = P.θ₃ := by
  rw [emitProb_apply]
  simp

-- The genotype probabilities of a diploid state sum to `1`.
example (P : Params) (z₁ z₂ : State single) (col : (Σ j : Fin 2, Fin (single j)) → Bool) :
    ∑ g : Fin 3, genotypeEmit P single z₁ z₂ (col, g) = 1 :=
  sum_genotypeEmit z₁ z₂ col

-- The posterior ancestry probabilities at a site, from forward–backward, sum to `1`.
example (P : Params) (r : ℕ → ℝ≥0) (x : ℕ → Obs single)
    (hL : likelihood (hmm P single r 3) x (1 + 1) ≠ 0) :
    ∑ i, ∑ c, smoothed x (hmm P single r 3) 1 1 (⟨1, by norm_num⟩, (i, c)) = 1 :=
  sum_smoothed_ancestry r x (by norm_num) 1 hL

-- With `T = 0` and `p₁ = 0` the first ancestry and panel copy as in the Li–Stephens model.
example (r : ℝ≥0) (k k' : Fin (single 0)) :
    trans still single r (0, ⟨0, k⟩) (0, ⟨0, k'⟩) =
      Cslib.Bioinformatics.PopulationStructure.LiStephens.trans (K := single 0)
        (1 - Real.exp (-((still.ρ 0 : ℝ) * r))) k k' :=
  trans_eq_liStephens_trans r rfl rfl k k'

end CSLibExtTest.Bioinformatics.PopulationStructure.Hapmix
