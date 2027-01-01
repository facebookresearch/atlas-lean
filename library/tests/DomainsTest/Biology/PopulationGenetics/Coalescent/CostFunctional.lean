/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.CostFunctional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for finite-alleles coalescent costs
-/

open Domains.Biology.PopulationGenetics.Coalescent.CostFunctional

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.CostFunctional

noncomputable section

-- In the one-type model there is just one configuration of each size.
example : IsSamplingLaw 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) := by
  rw [isSamplingLaw_iff]
  refine ⟨fun _ _ => zero_lt_one, by simp, by simp, ?_⟩
  intro x hx
  simp only [Fin.sum_univ_one] at hx
  have h : ¬x 0 ≤ 1 := by omega
  have hp : (0 : ℝ) < x 0 := by exact_mod_cast (show 0 < x 0 by omega)
  have hπ : ∀ z : Fin 1 → ℕ, conditionalType (fun _ => 1) z 0 = 1 := by
    intro z
    simp [conditionalType_def, div_self (show (z 0 : ℝ) + 1 ≠ 0 by positivity)]
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [backwardProb_none, backwardProb_merge, backwardProb_mutation, h, hπ]
  field_simp
  ring

-- A forward 0 → 1 mutation removes a type-1 lineage backwards. This checks both the orientation
-- of the matrix and the ratio of conditional probabilities at the reduced counts (2,0).
example : backwardProb 3 !![2/3, 1/3; 2/3, 1/3]
    (fun x => 2 * ((x 0 : ℝ) + 1) / ((x 0 + x 1 + 1 : ℝ) * (x 0 + x 1 + 2 : ℝ)))
    ![2, 1] (some (.inr (0, 1))) = 4/15 := by
  norm_num [backwardProb_mutation, conditionalType_def, Fin.sum_univ_two, Pi.single_apply,
    Matrix.vecHead, Matrix.vecTail]

-- The very first mutation is silent but has a specific label. Even though the two diagonal
-- displacements agree, only the second diagonal count increases, and the cost is charged once.
example : samplePath (fun _ v _ => if v = 0 then 3 else 5) 2 ![1, 1]
    (fun _ => some (.inr (1, 1))) (1/2) ⟨1/2, by norm_num, le_rfl⟩ =
    (3, ![1/2, 1/2], Pi.single (1, 1) 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · norm_num [samplePath_apply, displacement_mutation]
  · funext i
    fin_cases i <;>
      norm_num [samplePath_apply, counts_succ, counts_zero, scaled_apply, Pi.single_apply,
        Matrix.vecHead, Matrix.vecTail]
  · funext ij
    norm_num [samplePath_apply, Pi.single_apply, eq_comm]

-- At size two with one type and θ = 1, merger and silent mutation have probability 1/2
-- each. The charge uses the pre-step scaled count 1, not the post-merger count 1/2.
example : sampleExpectation 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1)
    (fun _ v y => y 0 + if v 0 = 0 then 2 else 4) 2 ![2] (t := 1/2)
    (fun f => (f ⟨1/2, by norm_num, le_rfl⟩).1) = 4 := by
  rw [sampleExpectation_def]
  rw [show ⌊(1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ)⌋₊ = 1 by norm_num]
  dsimp only
  rw [← (Equiv.funUnique (Fin 1) (Option (Mark 1))).symm.sum_comp]
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  norm_num [backwardProb_none, backwardProb_merge, backwardProb_mutation, samplePath_apply,
    scaled_apply, counts_zero, displacement_merge, displacement_mutation, conditionalType_def,
    Equiv.funUnique, Equiv.piUnique, Matrix.vecHead, Pi.single_apply]

-- With no time to jump, the word is empty and cost starts at one.
example {d n : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) (p : (Fin d → ℕ) → ℝ)
    (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (x : Fin d → ℕ) :
    sampleExpectation θ P p c n x (t := 0) (fun f => (f ⟨0, le_rfl, le_rfl⟩).1) = 1 := by
  simp [sampleExpectation_def, samplePath_apply]

-- At time zero both paths agree if they start at the same scaled counts.
example {d n : ℕ} (x : Fin d → ℕ) (w : ℕ → Option (Mark d))
    (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (a : Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d × Fin d → (Fin d → ℝ) → ℝ) (t : ℝ) (ht : 0 ≤ t) (ω : MutationPaths d t) :
    limitPath (scaled n x) a b ht ω ⟨0, le_rfl, ht⟩ =
      samplePath c n x w t ⟨0, le_rfl, ht⟩ := by
  simp [limitPath_zero, samplePath_apply, counts_zero, Pi.zero_def]

end

end DomainsTest.Biology.PopulationGenetics.Coalescent.CostFunctional
