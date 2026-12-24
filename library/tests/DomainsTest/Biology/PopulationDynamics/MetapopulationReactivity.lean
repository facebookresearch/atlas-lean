/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MetapopulationReactivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the reactivity of linear metapopulation models

Two patches whose adults do not move, with births `F = !![1, 3; 2, 0]` and deaths
`V = diagonal ![2, 4]`: the matrix `A = F - V = !![-1, 3; 2, -4]` has column sums `(1, -1)`, and the
next-generation matrix `K = F V⁻¹ = !![1/2, 3/4; 1, 0]` has column sums `(3/2, 3/4)`, so patch `0`
is a source and patch `1` a sink. The ℓ¹ reactivity is `1` and the ℓ¹ attenuation is `-1`.

A second model, `F' = !![0, 0; 2, 1]` and `V' = diagonal ![2, 1]`, has `A' = !![-2, 0; 2, 0]`: both
column sums vanish, so it is not reactive in the ℓ¹ norm, while the state `(1, 3)` has positive ℓ²
growth rate `2/5`, so it is reactive in the ℓ² norm.

A scalar model on three patches, `F = 3 • 1` and `V = 2 • 1`, has `R₀ = 3/2`, and every vector
with entries summing to `1` is an eigenvector of `K` for `R₀`: for `v = (1/2, 1/4, 1/4)` the
weighted sum of the column sums of `K` is `R₀`.

A third two-patch model, `F = !![0, 4; 0, 0]` and `V = 1`, has ℓ² reactivity `1`, the largest
eigenvalue of the symmetric part of `A = !![-1, 4; 0, -1]`. A fourth, `F = !![1/2, 1/4; 1/4, 1/2]`
and `V = 1`, has only sinks, so by the diagonal case of the main theorem it is not reactive in the
ℓ¹ norm and it attenuates.
-/

open Matrix Domains.Biology.PopulationDynamics.MetapopulationReactivity
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 R0_smul_one_of_nonneg)

namespace DomainsTest.Biology.PopulationDynamics.MetapopulationReactivity

private noncomputable def F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 2, 0]

private noncomputable def V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]

-- The hypotheses of the main theorem for the two-patch model, and the nonnegative off-diagonal
-- entries of `A = F - V`.
private theorem model_facts : (∀ i j, 0 ≤ F i j) ∧ V.IsNonsingularMMatrix ∧
    ∀ i j, i ≠ j → 0 ≤ (F - V) i j := by
  refine ⟨fun i j => ?_, isNonsingularMMatrix_diagonal fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [F]
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [F, V]

-- The next-generation matrix of the two-patch model.
private theorem nextGen_eq : F * V⁻¹ = !![1 / 2, 3 / 4; 1, 0] := by
  have hinv : V⁻¹ = diagonal ![1 / 2, 1 / 4] := by
    refine inv_eq_right_inv ?_
    rw [V, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [F, mul_diagonal]

-- The column sums `λ = (1, -1)` of `A` and `R = (3/2, 3/4)` of `K`.
private theorem colSums : 1 ᵥ* (F - V) = ![1, -1] ∧ 1 ᵥ* (F * V⁻¹) = ![3 / 2, 3 / 4] := by
  rw [nextGen_eq]
  constructor <;> funext j <;> fin_cases j <;>
    simp [F, V, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

-- `λ_j = d_j (R_j - 1)` on each patch, with `d = (2, 4)`.
example : (1 ᵥ* (F - V)) 0 = V 0 0 * ((1 ᵥ* (F * V⁻¹)) 0 - 1) ∧
    (1 ᵥ* (F - V)) 1 = V 1 1 * ((1 ᵥ* (F * V⁻¹)) 1 - 1) := by
  obtain ⟨hcolA, hcolK⟩ := colSums
  rw [hcolA, hcolK]
  norm_num [V]

-- The ℓ¹ reactivity and attenuation are the extreme column sums `1` and `-1`.
example : l1Reactivity (F - V) = 1 ∧ l1Attenuation (F - V) = -1 := by
  rw [(isGreatest_l1Reactivity model_facts.2.2).2,
    (isLeast_l1Attenuation model_facts.2.2).2, colSums.1]
  constructor
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j <;> norm_num
    · exact le_of_eq_of_le (by norm_num) (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ => ?_)
    · exact le_of_le_of_eq (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))) (by norm_num)
    · fin_cases j <;> norm_num

-- One individual on the sink patch `1`: the total population initially declines at rate `-1`.
example : initialGrowthRate (fun x => ∑ i, |x i|) (F - V) (Pi.single 1 1) = -1 := by
  have h0 : (0 : Fin 2 → ℝ) ≤ Pi.single 1 1 := by
    intro i
    fin_cases i <;> simp
  rw [initialGrowthRate_l1 model_facts.2.2 h0, colSums.1]
  norm_num [Fin.sum_univ_two]

-- Patch `0` is a source and patch `1` a sink, and adults do not move: by the main theorem the model
-- is reactive and attenuates in the ℓ¹ norm.
example : 0 < l1Reactivity (F - V) ∧ l1Attenuation (F - V) < 0 := by
  have hS : ∀ j ∈ (Set.univ : Set (Fin 2)), (∀ i, i ≠ j → V i j = 0) ∧ 0 < V j j :=
    fun j _ => ⟨fun i hij => by simp [V, diagonal_apply_ne _ hij],
      by fin_cases j <;> norm_num [V]⟩
  have h := ((reactivity_source_sink model_facts.1 model_facts.2.1).2.2.1 Set.univ hS).2
  refine ⟨h.1 ⟨0, Set.mem_univ _, ?_⟩, h.2 ⟨1, Set.mem_univ _, ?_⟩⟩ <;> rw [colSums.2] <;> norm_num

-- A model that is reactive in the ℓ² norm but not in the ℓ¹ norm.
example : l1Reactivity (!![0, 0; 2, 1] - diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
    0 < l2Reactivity (!![0, 0; 2, 1] - diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hA' : ∀ i j, i ≠ j →
      0 ≤ (!![0, 0; 2, 1] - diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  have hx : (![1, 3] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congr_fun h 0
  refine ⟨?_, ?_⟩
  · rw [(isGreatest_l1Reactivity hA').2]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two]
    · exact le_of_eq_of_le (by norm_num [vecMul, dotProduct, Fin.sum_univ_two])
        (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
  · have h := (isGreatest_l2Reactivity
      (!![0, 0; 2, 1] - diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)).1.2 ⟨![1, 3], hx, rfl⟩
    rw [initialGrowthRate_l2 _ hx] at h
    refine lt_of_lt_of_le ?_ h
    norm_num [dotProduct, mulVec, Fin.sum_univ_two]

-- The weighted-sum identity for `R₀` on a scalar model with three patches.
example : R0 ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((2 : ℝ) • 1) = 3 / 2 ∧
    R0 ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((2 : ℝ) • 1) =
      ∑ j, (1 ᵥ* ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) * ((2 : ℝ) • 1)⁻¹)) j *
        ![1 / 2, 1 / 4, 1 / 4] j := by
  have hR0 : R0 ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((2 : ℝ) • 1) = 3 / 2 :=
    R0_smul_one_of_nonneg (by norm_num) (by norm_num)
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, one_mul]
    norm_num
  have hF3 : ∀ i j, 0 ≤ ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
    intro i j
    by_cases h : i = j <;> simp [h]
  have hV3 : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsNonsingularMMatrix :=
    isNonsingularMMatrix_smul_one (by norm_num)
  refine ⟨hR0, (reactivity_source_sink hF3 hV3).2.1 _ ?_ ?_⟩
  · norm_num [Fin.sum_univ_three]
  · rw [hR0, hinv, smul_mul_smul_comm, one_mul, smul_mulVec, one_mulVec]
    norm_num

-- A third model, `F = !![0, 4; 0, 0]` and `V = 1`, so `A = !![-1, 4; 0, -1]`: its ℓ² reactivity is
-- `1`, attained at `(1, 1)`, and by the main theorem `1` is then the largest real eigenvalue of the
-- symmetric part `!![-1, 2; 2, -1]` (whose eigenvalues are `1` and `-3`).
example : l2Reactivity (!![0, 4; 0, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    IsGreatest {μ : ℝ | ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
      ((1 / 2 : ℝ) • ((!![0, 4; 0, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (!![0, 4; 0, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) *ᵥ x = μ • x} 1 := by
  have hF4 : ∀ i j, 0 ≤ (!![0, 4; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hV1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix := by
    simpa using isNonsingularMMatrix_smul_one (ι := Fin 2) (c := 1) one_pos
  have h := (reactivity_source_sink hF4 hV1).1.2.2
  have hval : l2Reactivity (!![0, 4; 0, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hrx⟩ := h.1.1
      rw [← hrx, initialGrowthRate_l2 _ hx]
      refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      simp only [dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1)]
    · have hx : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congr_fun h0 0
      have h1 := h.1.2 ⟨![1, 1], hx, rfl⟩
      rw [initialGrowthRate_l2 _ hx] at h1
      refine le_trans (le_of_eq ?_) h1
      norm_num [dotProduct, mulVec, Fin.sum_univ_two]
  exact ⟨hval, hval ▸ h.2.1⟩

-- With `V = 1` diagonal and `F = !![1/2, 1/4; 1/4, 1/2]`, every patch is a sink (`R = (3/4, 3/4)`):
-- by the diagonal case of the main theorem the model is not reactive in the ℓ¹ norm, and it
-- attenuates.
example : l1Reactivity (!![1 / 2, 1 / 4; 1 / 4, 1 / 2] - 1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 0 ∧
    l1Attenuation (!![1 / 2, 1 / 4; 1 / 4, 1 / 2] - 1 : Matrix (Fin 2) (Fin 2) ℝ) < 0 := by
  have hF5 : ∀ i j, 0 ≤ (!![1 / 2, 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hV1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix := by
    simpa using isNonsingularMMatrix_smul_one (ι := Fin 2) (c := 1) one_pos
  have hdiag : ∀ j : Fin 2, (∀ i, i ≠ j → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0) ∧
      0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) j j :=
    fun j => ⟨fun i hij => one_apply_ne hij, by simp⟩
  have hsinks : 1 ᵥ* ((!![1 / 2, 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) * 1⁻¹) =
      ![3 / 4, 3 / 4] := by
    rw [inv_one, Matrix.mul_one]
    funext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hreact, hatten⟩ := (reactivity_source_sink hF5 hV1).2.2.2 hdiag
  refine ⟨not_lt.1 fun hpos => ?_, hatten.2 ?_⟩
  · have hmax := hreact.1 hpos
    rw [hsinks] at hmax
    obtain ⟨j, -, hj⟩ := (Finset.lt_sup'_iff _).1 hmax
    fin_cases j <;> norm_num at hj
  · rw [hsinks, Finset.inf'_lt_iff]
    exact ⟨0, Finset.mem_univ _, by norm_num⟩

end DomainsTest.Biology.PopulationDynamics.MetapopulationReactivity
