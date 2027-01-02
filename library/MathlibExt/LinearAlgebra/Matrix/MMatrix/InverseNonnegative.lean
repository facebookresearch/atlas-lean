/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Normed
import MathlibExt.Analysis.PerronEigenvector

/-!
# Inverse nonnegativity characterizes nonsingular M-matrices among Z-matrices
-/

public section

namespace Matrix

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted
open WantedExt.Analysis.PerronEigenvectorWanted
open scoped Matrix.Norms.Operator

/-- A real square matrix with nonpositive off-diagonal entries is a nonsingular M-matrix
(all its complex eigenvalues have positive real part) if and only if it is invertible and
its inverse is entrywise nonnegative. This includes the empty matrix, for which both
conditions hold.

Source: A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM,
1994, Chapter 6, Theorem 2.3, the equivalence for Z-matrices of condition (G20) (every eigenvalue
has positive real part), which the existing nonsingular M-matrix page takes as its definition,
and condition (N38) (nonsingular with a nonnegative inverse).
<https://doi.org/10.1137/1.9781611971262>

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003,
Section 1.10, Definition 1.30 (M-matrices as nonsingular Z-matrices with positive diagonal and
nonnegative inverse) and Theorem 1.32 (the positive diagonal follows from the other conditions). -/
theorem IsZMatrix.isNonsingularMMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j := by
  refine ⟨fun h => ⟨h.isUnit, h.inv_nonneg⟩, ?_⟩
  rintro ⟨hu, hinv⟩
  refine ⟨hA, fun z hz => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [spectrum.of_subsingleton] at hz
  obtain ⟨s, hs⟩ := (Set.finite_range fun i => A i i).bddAbove
  set B := s • (1 : Matrix ι ι ℝ) - A with hBdef
  have hB : ∀ i j, 0 ≤ B i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [B] using (show A i i ≤ s from hs (Set.mem_range_self i))
    · simp [B, one_apply_ne hij, hA i j hij]
  obtain ⟨v, hv₀, hv, heig⟩ := perron_eigenvector_nonneg B hB
  have hr : (spectralRadius ℂ (toComplexMatrix B)).toReal < s := by
    by_contra! h
    have hle : s • v ≤ B *ᵥ v := heig.symm ▸ smul_le_smul_of_nonneg_right h hv
    rw [hBdef, sub_mulVec, smul_mulVec, one_mulVec, le_sub_self_iff] at hle
    have hnonpos : A⁻¹ *ᵥ (A *ᵥ v) ≤ 0 := fun i =>
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hinv i j) (hle j)
    rw [mulVec_mulVec, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hu), one_mulVec] at hnonpos
    exact hv₀ (le_antisymm hnonpos hv)
  have hmem : z + (s : ℂ) ∈ spectrum ℂ (toComplexMatrix B) := by
    change z + (s : ℂ) ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))
    rw [hBdef, sub_eq_add_neg, Matrix.map_add _ (map_add _), map_smul_one_algebraMap,
      spectrum.add_mem_add_iff]
    exact hz
  have hnorm : ‖z + (s : ℂ)‖ₑ ≤ spectralRadius ℂ (toComplexMatrix B) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ hmem le_rfl
  have hfin : spectralRadius ℂ (toComplexMatrix B) ≠ ⊤ :=
    ((spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top).ne
  have hlt := (ENNReal.toReal_mono hfin hnorm).trans_lt hr
  rw [toReal_eNorm] at hlt
  simpa using (Complex.re_le_norm _).trans_lt hlt

end Matrix
