/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EckartYoung
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Analysis.FunctionalAnalysis.SchurTest
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Entrywise accuracy of a maximum-volume matrix cross

A one-row, one-column border converts an entry error into a determinant ratio. All cofactors
of the border are bounded by the volume of the pivot. Schur's norm test bounds the adjugate,
and the operator-norm Eckart–Young theorem compares the border to the next singular value.
-/

public section

open MathlibExt.Analysis.FunctionalAnalysis.SchurTest
open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

namespace Matrix
namespace MaxVolume

variable {m n r : ℕ}

private abbrev sel {a b : ℕ} (f : Fin a ↪ Fin b) : Matrix (Fin a) (Fin b) ℝ :=
  (1 : Matrix (Fin b) (Fin b) ℝ).submatrix f id

private lemma selector_bounds {a b : ℕ} (f : Fin a ↪ Fin b) :
    (∀ i, ∑ j, ‖sel f i j‖ ≤ 1) ∧ (∀ j, ∑ i, ‖sel f i j‖ ≤ 1) := by
  constructor
  · intro i; simp [sel, Matrix.one_apply, apply_ite]
  · intro j; by_cases h : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h; simp [sel, Matrix.one_apply, apply_ite, f.injective.eq_iff]
    · have ne (i) : f i ≠ j := fun e ↦ h ⟨i, e⟩
      simp [sel, ne]

private lemma compression (A : Matrix (Fin m) (Fin n) ℝ) (f : Fin (r + 1) ↪ Fin m)
    (g : Fin (r + 1) ↪ Fin n) : (sel f) * A * (sel g)ᵀ = A.submatrix f g := by
  ext i j; simp [sel, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite]

-- A bounded adjugate forces the determinant of a bordered compression to be small.
private lemma border_bound (A : Matrix (Fin m) (Fin n) ℝ) (f : Fin (r + 1) ↪ Fin m)
    (g : Fin (r + 1) ↪ Fin n) (M : ℝ) (hp : 0 < M)
    (h : ∀ i j, |(A.submatrix f g).adjugate i j| ≤ M) :
    |(A.submatrix f g).det| ≤ ((r + 1 : ℝ) * M) * A.toEuclideanLin.singularValues r := by
  let B := A.submatrix f g
  let c := (r + 1 : ℝ) * M
  have cp : 0 < c := mul_pos (by positivity) hp
  let P := (sel f).toEuclideanLin
  let Q := (sel g)ᵀ.toEuclideanLin
  let T := A.toEuclideanLin
  have factor : B.toEuclideanLin = P ∘ₗ T ∘ₗ Q := by
    rw [show B = _ from (compression A f g).symm]
    simp only [toEuclideanLin, toLpLin_mul 2 2 2, LinearMap.comp_assoc]; rfl
  have restrict (x) : ‖P x‖ ≤ ‖x‖ := by
    simpa only [one_mul, Real.sqrt_one] using
      schur_apply_le (sel f) zero_le_one zero_le_one (selector_bounds f).1 (selector_bounds f).2 x
  have extend (z) : ‖Q z‖ ≤ ‖z‖ := by
    simpa only [one_mul, Real.sqrt_one] using
      schur_apply_le (sel g)ᵀ zero_le_one zero_le_one (selector_bounds g).2 (selector_bounds g).1 z
  have adj (y) : ‖B.adjugate.toEuclideanLin y‖ ≤ c * ‖y‖ := by
    have row (i) : ∑ j, ‖B.adjugate i j‖ ≤ c := by
      calc _ ≤ ∑ _j : Fin (r + 1), M := Finset.sum_le_sum fun j _ ↦ h i j
           _ = c := by simp [c]
    have col (j) : ∑ i, ‖B.adjugate i j‖ ≤ c := by
      calc _ ≤ ∑ _i : Fin (r + 1), M := Finset.sum_le_sum fun i _ ↦ h i j
           _ = c := by simp [c]
    simpa only [← sq, Real.sqrt_sq cp.le] using schur_apply_le B.adjugate cp.le cp.le row col y
  change |B.det| ≤ c * T.singularValues r
  rw [mul_comm c]; apply (div_le_iff₀ cp).mp
  rw [← eckartYoung_best_rank_approx_operator_norm T r]
  apply le_csInf
  · refine ⟨_, 0, ?_, rfl⟩; rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  · rintro _ ⟨L, rankL, rfl⟩
    let F := L ∘ₗ Q
    have dim : Module.finrank ℝ F.range ≤ r :=
      (Submodule.finrank_mono (LinearMap.range_comp_le_range Q L)).trans rankL
    have ker : ∃ z ≠ 0, F z = 0 := by
      by_contra! hn
      have zero : F.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (fun z e ↦ by_contra fun hnz ↦ hn z hnz e)
      have add := F.finrank_range_add_finrank_ker
      rw [zero, finrank_bot, add_zero, finrank_euclideanSpace_fin] at add; omega
    obtain ⟨z, hz, kill⟩ := ker
    have action : B.toEuclideanLin z = P ((T - L) (Q z)) := by
      change L (Q z) = 0 at kill; rw [factor]; simp [kill]
    have res : ‖B.toEuclideanLin z‖ ≤ ‖(T - L).toContinuousLinearMap‖ * ‖z‖ := by
      rw [action]; exact (restrict _).trans (((T - L).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (extend z) (norm_nonneg _)))
    have detAction : B.adjugate.toEuclideanLin (B.toEuclideanLin z) = B.det • z := by
      apply WithLp.ofLp_injective
      change B.adjugate *ᵥ (B *ᵥ z.ofLp) = B.det • z.ofLp
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have prod := (adj (B.toEuclideanLin z)).trans (mul_le_mul_of_nonneg_left res cp.le)
    rw [detAction, norm_smul, Real.norm_eq_abs, ← mul_assoc] at prod
    apply (div_le_iff₀ cp).mpr; rw [mul_comm]
    exact le_of_mul_le_mul_right prod (norm_pos_iff.mpr hz)

-- In the fresh row and column, the scalar Schur complement is the cross error.
private lemma border_det (A : Matrix (Fin m) (Fin n) ℝ) (ri : Fin r ↪ Fin m) (ci : Fin r ↪ Fin n)
    {i : Fin m} {j : Fin n} (hi : i ∉ Set.range ri) (hj : j ∉ Set.range ci)
    (nz : (A.submatrix ri ci).det ≠ 0) :
    (A.submatrix (Fin.Embedding.snoc ri hi) (Fin.Embedding.snoc ci hj)).det =
      (A.submatrix ri ci).det *
        (A - A.submatrix id ci * (A.submatrix ri ci)⁻¹ * A.submatrix ri id) i j := by
  let U := A.submatrix ri ci
  let X : Matrix (Fin r) (Fin 1) ℝ := of fun p _ ↦ A (ri p) j
  let Y : Matrix (Fin 1) (Fin r) ℝ := of fun _ q ↦ A i (ci q)
  let Z : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ A i j
  let B := A.submatrix (Fin.Embedding.snoc ri hi) (Fin.Embedding.snoc ci hj)
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  have el (p : Fin r) : e (Sum.inl p) = p.castSucc := rfl
  have er (p : Fin 1) : e (Sum.inr p) = Fin.last r := by fin_cases p; apply Fin.ext; simp [e]
  have eq : B.submatrix e e = fromBlocks U X Y Z := by
    ext p q; cases p <;> cases q <;>
      simp only [B, U, X, Y, Z, submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, el, er, Fin.Embedding.snoc_castSucc,
        Fin.Embedding.snoc_last, of_apply]
  let _ := U.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr nz)
  change B.det = _
  rw [← det_submatrix_equiv_self e B, eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one]; rfl

end MaxVolume

open MaxVolume in
/-- **Maximum-volume cross approximation in the entrywise maximum norm.**
Choose an invertible $r\times r$ submatrix $U$ of a real matrix $A$ having largest absolute
determinant among submatrices of this size. If $C$ and $R$ are the corresponding full columns
and rows, then every entry of $A-CU^{-1}R$ is bounded in absolute value by
$(r + 1)\sigma_{r+1}(A)$, where the largest singular value has index one.

Source: F. de Hoog and M. Hegland, *A note on error bounds for pseudo skeleton approximations
of matrices*, Linear Algebra and its Applications 669 (2023), 102–117,
doi:10.1016/j.laa.2023.03.024; read in arXiv:2107.01819v2 (https://arxiv.org/pdf/2107.01819v2),
Definition 1 and Theorem 1, p. 2. They attribute this square-pivot bound to Goreinov and
Tyrtyshnikov. The empty-pivot case is derived here. -/
theorem abs_cross_error_le_of_maximal_minor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ri : Fin r ↪ Fin m) (ci : Fin r ↪ Fin n) (nz : (A.submatrix ri ci).det ≠ 0)
    (maximal : ∀ (s : Fin r ↪ Fin m) (t : Fin r ↪ Fin n),
      |(A.submatrix s t).det| ≤ |(A.submatrix ri ci).det|) (i : Fin m) (j : Fin n) :
    |(A - A.submatrix id ci * (A.submatrix ri ci)⁻¹ * A.submatrix ri id) i j| ≤
      (r + 1 : ℝ) * A.toEuclideanLin.singularValues r := by
  let U := A.submatrix ri ci
  let C := A.submatrix id ci
  let R := A.submatrix ri id
  have unit : IsUnit U.det := isUnit_iff_ne_zero.mpr nz
  have nn := mul_nonneg (by positivity : 0 ≤ (r + 1 : ℝ)) (A.toEuclideanLin.singularValues_nonneg r)
  by_cases hi : i ∈ Set.range ri
  · obtain ⟨k, rfl⟩ := hi
    have fit : (C * U⁻¹ * R) (ri k) j = A (ri k) j := by
      change ((U * U⁻¹) * R) k j = _; rw [mul_nonsing_inv _ unit, Matrix.one_mul]; rfl
    change |A (ri k) j - (C * U⁻¹ * R) (ri k) j| ≤ _; rwa [fit, sub_self, abs_zero]
  by_cases hj : j ∈ Set.range ci
  · obtain ⟨k, rfl⟩ := hj
    have fit : (C * U⁻¹ * R) i (ci k) = A i (ci k) := by
      rw [Matrix.mul_assoc]; change (C * (U⁻¹ * U)) i k = _
      rw [nonsing_inv_mul _ unit, Matrix.mul_one]; rfl
    change |A i (ci k) - (C * U⁻¹ * R) i (ci k)| ≤ _; rwa [fit, sub_self, abs_zero]
  let f := Fin.Embedding.snoc ri hi
  let g := Fin.Embedding.snoc ci hj
  have cofactor (a b : Fin (r + 1)) : |(A.submatrix f g).adjugate a b| ≤ |U.det| := by
    rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact maximal (b.succAboveOrderEmb.toEmbedding.trans f)
      (a.succAboveOrderEmb.toEmbedding.trans g)
  have bound := border_bound A f g |U.det| (abs_pos.mpr nz) cofactor
  rw [show (A.submatrix f g).det = _ from border_det A ri ci hi hj nz, abs_mul] at bound
  apply le_of_mul_le_mul_left _ (abs_pos.mpr nz)
  simpa only [U, mul_assoc, mul_left_comm, mul_comm] using bound

end Matrix
