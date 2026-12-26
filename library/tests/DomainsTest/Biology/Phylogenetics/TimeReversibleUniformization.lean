/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TimeReversibleUniformization
import Domains.Biology.Phylogenetics.GTRIdentifiability

/-!
# Tests for the uniformization stability of time-reversible models

* The Jukes–Cantor matrix lies in `GTR_π⁺` for the uniform distribution, and the F81 matrix lies in
  the equivariant model `TR⁺_(π,G)` for every permutation group `G`.
* The Tamura–Nei matrix with all three rates equal to `1` is the F81 matrix, and with both
  transition rates equal to `κ` and transversion rate `1` it is the HKY85 matrix.
* The Tamura–Nei model is uniformization stable.
* On three states, two time-reversible rate matrices with different distributions have a sum that
  does not lie in `GTR⁺`.
-/

namespace MathlibExt.Biology.Phylogenetics.SubstitutionModels.TimeReversibleUniformizationTests

open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open WantedExt.Biology.UniformizationStabilityWanted Matrix ProbabilityTheory

/-! ## Jukes–Cantor and F81 -/

-- The Jukes–Cantor matrix lies in `GTR_π⁺` for the uniform distribution.
example : f81Rate (fun _ => 1 / 4) ∈ gtrModel (fun _ : Fin 4 => (1 : ℝ) / 4) :=
  ⟨gtrRate_mem_gtrSubspace _ (by ext; simp), isRateMatrix_f81Rate fun _ => by norm_num⟩

-- The F81 matrix lies in the equivariant model of every permutation group `G`.
example (π : Fin 4 → ℝ) (hπ : ∀ i, 0 ≤ π i) (G : Subgroup (Equiv.Perm (Fin 4))) :
    f81Rate π ∈ equivariantModel π G :=
  ⟨⟨Matrix.of fun _ _ => 1, by ext; simp, fun _ _ => by ext; simp, rfl⟩,
    isRateMatrix_f81Rate hπ⟩

-- With all three rates equal to `1`, the Tamura–Nei matrix is the F81 matrix.
example (π : Fin 4 → ℝ) : tn93Rate π 1 1 1 = f81Rate π :=
  GTRIdentifiability.gtrRate_congr_offDiag π fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [tn93Exchangeability]

-- With both transition rates equal to `κ` and transversion rate `1`, the Tamura–Nei matrix is the
-- HKY85 matrix.
example (π : Fin 4 → ℝ) (κ : ℝ) : tn93Rate π κ κ 1 = hkyRate π κ :=
  GTRIdentifiability.gtrRate_congr_offDiag π fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [tn93Exchangeability, hkyExchangeability]

-- Uniformization stability of the Tamura–Nei model, from the theorem.
example : IsUniformizationStable 4 tamuraNeiModel :=
  (timeReversible_isUniformizationStable (n := 4)).2.2.2.1

/-! ## A sum of time-reversible matrices that is not time-reversible -/

/-- A rate matrix in detailed balance with `(1/4, 1/4, 1/2)`. -/
abbrev reversibleA : Matrix (Fin 3) (Fin 3) ℝ := !![-3, 1, 2; 1, -3, 2; 1, 1, -2]

/-- A rate matrix in detailed balance with the uniform distribution. -/
abbrev reversibleB : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 1; 0, 0, 0; 1, 0, -1]

example : reversibleA ∈ generalTimeReversibleModel 3 := by
  refine ⟨![1 / 4, 1 / 4, 1 / 2], fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_three], mem_gtrSubspace_iff.mpr ⟨fun i j => ?_, fun i => ?_⟩,
    ⟨fun i j h => ?_, fun i => ?_⟩⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp_all [Fin.sum_univ_three] <;> norm_num

example : reversibleB ∈ generalTimeReversibleModel 3 := by
  refine ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp,
    mem_gtrSubspace_iff.mpr ⟨fun i j => ?_, fun i => ?_⟩, ⟨fun i j h => ?_, fun i => ?_⟩⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp_all [Fin.sum_univ_three]

-- The sum does not lie in `GTR⁺`.
example : reversibleA + reversibleB ∉ generalTimeReversibleModel 3 := by
  rintro ⟨ρ, hρ, -, hm, -⟩
  have hdb := (mem_gtrSubspace_iff.mp hm).1
  have h01 := hdb 0 1
  have h02 := hdb 0 2
  have h12 := hdb 1 2
  simp at h01 h02 h12
  linarith [hρ 0]

end MathlibExt.Biology.Phylogenetics.SubstitutionModels.TimeReversibleUniformizationTests
