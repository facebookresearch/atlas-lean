/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.DAGPrecisionDecomposition

/-!
# Chain and collider tests for DAG precision decomposition

The chain has a nonzero covariance fixed by regression on a single parent. Changing only that
covariance from $1$ to $1/2$ preserves positive definiteness but breaks the regression. The
collider has uncorrelated roots with nonzero precision between them and a nonunit determinant ratio.
-/

open Matrix Matrix.DAGPrecision Finset

namespace MathlibExtTest.Probability.Statistics.DAGPrecisionDecomposition

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def chain : Fin 3 → Finset (Fin 3) := ![∅, {0}, {1}]
private def collider : Fin 3 → Finset (Fin 3) := ![∅, ∅, {0, 1}]
private def chainCov (t : ℝ) : Mat 3 := !![1, 1, t; 1, 2, 2; t, 2, 3]
private def colliderCov : Mat 3 := !![1, 0, 1; 0, 1, 1; 1, 1, 4]

private noncomputable abbrev fittedCov {n : ℕ} (S : Mat n) (A : Finset (Fin n)) (j i : Fin n) :=
  ∑ k : A, S j k * ((S.toSquareBlockProp (fun j => j ∈ A))⁻¹ *ᵥ (fun a : A ↦ S a i)) k

private abbrev Regresses {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) :=
  ∀ i j, j < i → j ∉ pa i → S j i = fittedCov S (pa i) j i

private noncomputable abbrev blockSum {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) :=
  ∑ i, (extend (insert i (pa i)) (S.toSquareBlockProp (fun j => j ∈ insert i (pa i)))⁻¹ -
    extend (pa i) (S.toSquareBlockProp (fun j => j ∈ pa i))⁻¹)

private noncomputable abbrev detRatio {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) :=
  ∏ i, (S.toSquareBlockProp (fun j => j ∈ pa i)).det /
        (S.toSquareBlockProp (fun j => j ∈ insert i (pa i))).det

/- All three positivity certificates use unit lower triangular `L` and positive diagonal `D`. -/
private def lower (a b c : ℝ) : Mat 3 := !![1, 0, 0; a, 1, 0; b, c, 1]

private theorem posDef_of_lower {S : Mat 3} (a b c d : ℝ) (hd : 0 < d)
    (h : S = lower a b c * diagonal ![1, 1, d] * (lower a b c)ᴴ) : S.PosDef := by
  rw [h]
  apply PosDef.mul_mul_conjTranspose_same
  · apply PosDef.diagonal
    intro i
    fin_cases i <;> simp_all
  · rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    simp [lower, det_fin_three]

private theorem chain_posDef : (chainCov 1).PosDef := by
  apply posDef_of_lower 1 1 1 1 (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chainCov, lower, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal]

private theorem perturbedChain_posDef : (chainCov (1 / 2)).PosDef := by
  apply posDef_of_lower 1 (1 / 2) (3 / 2) (1 / 2) (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chainCov, lower, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal]

private theorem collider_posDef : colliderCov.PosDef := by
  apply posDef_of_lower 0 1 1 2 (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [colliderCov, lower, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal]

/- The last regression predicts `S₀₁ (S₁₁)⁻¹ S₁₂ = 1 · (1/2) · 2`, independently of `t`. -/
private theorem chain_regression (t : ℝ) : fittedCov (chainCov t) (chain 2) 0 2 = 1 := by
  change fittedCov (chainCov t) {1} 0 2 = 1
  rw [fittedCov, Fintype.sum_subsingleton _ ⟨1, by simp⟩, Matrix.inv_subsingleton, mulVec_diagonal]
  norm_num [Matrix.toSquareBlockProp, Matrix.toBlock, chainCov, Ring.inverse_eq_inv]

private theorem chain_markov_iff (t : ℝ) : Regresses (chainCov t) chain ↔ t = 1 := by
  constructor
  · intro h
    exact (h 2 0 (by decide) (by decide)).trans (chain_regression t)
  · rintro rfl i j hlt hn
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hlt (by decide)
      | exact (hn (by decide)).elim
      | exact (chain_regression 1).symm

/-- Negative control: the perturbation is still a covariance, but fails the chain covariance
regression. -/
private theorem perturbedChain_control :
    (chainCov (1 / 2)).PosDef ∧ ¬ Regresses (chainCov (1 / 2)) chain := by
  refine ⟨perturbedChain_posDef, ?_⟩
  rw [chain_markov_iff]
  norm_num

private theorem collider_markov : Regresses colliderCov collider := by
  intro i j hlt hn
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hlt (by decide)
    | exact (hn (by decide)).elim
    | change 0 = fittedCov colliderCov ∅ 0 1
      simp [fittedCov]

/- Independent checks: multiply each candidate inverse on the right, and expand each determinant. -/
private def chainPrecision : Mat 3 := !![2, -1, 0; -1, 2, -1; 0, -1, 1]
private noncomputable def colliderPrecision : Mat 3 :=
  !![3/2, 1/2, -1/2; 1/2, 3/2, -1/2; -1/2, -1/2, 1/2]

private theorem chain_inverse : (chainCov 1)⁻¹ = chainPrecision := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chainCov, chainPrecision, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private theorem collider_inverse : colliderCov⁻¹ = colliderPrecision := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [colliderCov, colliderPrecision, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]

/-- Dropping regression really breaks the conclusion: the block sum misses the endpoint entry. -/
private theorem perturbedChain_wrong_endpoint :
    blockSum (chainCov (1 / 2)) chain 0 2 = 0 ∧ ((chainCov (1 / 2))⁻¹) 0 2 = 2 := by
  constructor
  · norm_num [blockSum, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, chain, extend]
  · have hinv : (chainCov (1 / 2))⁻¹ = !![4, -4, 2; -4, 11/2, -3; 2, -3, 2] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [chainCov, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    rw [hinv]
    rfl

/-- Apply both conclusions of the public theorem to the chain, with its nonempty regression. -/
private theorem chain_decomposition :
    blockSum (chainCov 1) chain = chainPrecision ∧ detRatio (chainCov 1) chain = 1 := by
  obtain ⟨hs, hd⟩ := precision_decomposition (chainCov 1) chain_posDef chain (by decide)
    ((chain_markov_iff 1).2 rfl)
  refine ⟨hs.symm.trans chain_inverse, hd.symm.trans ?_⟩
  rw [chain_inverse]
  norm_num [chainPrecision, det_fin_three]

/-- In the collider the precision entry between roots is `1/2`, and the ratio is `1/2`, not `2`. -/
private theorem collider_decomposition :
    blockSum colliderCov collider = colliderPrecision ∧ detRatio colliderCov collider = 1 / 2 := by
  obtain ⟨hs, hd⟩ := precision_decomposition colliderCov collider_posDef collider (by decide)
    collider_markov
  refine ⟨hs.symm.trans collider_inverse, hd.symm.trans ?_⟩
  rw [collider_inverse]
  norm_num [colliderPrecision, det_fin_three]

example : colliderCov.det = 2 := by norm_num [colliderCov, det_fin_three]

/-- With empty parents the inverse parent block extends to zero. -/
private theorem empty_parent_block :
    extend (collider 0) (colliderCov.toSquareBlockProp (fun j => j ∈ collider 0))⁻¹ = 0 := by
  ext i j
  simp [extend, collider]

/-- The first root contributes exactly a one at `(0,0)`. -/
example :
    extend (insert 0 (collider 0))
      (colliderCov.toSquareBlockProp (fun j => j ∈ insert 0 (collider 0)))⁻¹ -
      extend (collider 0) (colliderCov.toSquareBlockProp (fun j => j ∈ collider 0))⁻¹ =
        !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  rw [empty_parent_block, sub_zero]
  change extend {0} (colliderCov.toSquareBlockProp (fun j => j ∈ ({0} : Finset (Fin 3))))⁻¹ = _
  rw [Matrix.inv_subsingleton]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [extend, Matrix.toSquareBlockProp, Matrix.toBlock,
      colliderCov, diagonal_apply, Ring.inverse_eq_inv]

/-- With no vertices, the two conclusions reduce to the empty sum and empty product. -/
private theorem empty_decomposition (S : Mat 0) : S⁻¹ = 0 ∧ S⁻¹.det = 1 := by
  have hS : S.PosDef := Subsingleton.elim S 1 ▸ PosDef.one
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty] using
    precision_decomposition S hS (fun _ ↦ ∅) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

end MathlibExtTest.Probability.Statistics.DAGPrecisionDecomposition
