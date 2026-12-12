/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Matrix.Order
import MathlibExt.Analysis.CStarAlgebra.RussoDye
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Data.Matrix.Basis

/-!
# The norm of a positive map between complex matrix algebras

On a unitary input, the images of its spectral projections are positive matrices. Stacking their
square roots into a single rectangular matrix gives the sharp norm estimate. The Russo–Dye
convex-hull theorem then extends the estimate to every contraction.
-/

namespace Matrix
namespace PositiveMapNorm

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

private abbrev M (ι : Type*) := Matrix ι ι ℂ

-- A phase-weighted sum of positive matrices is compressed from a diagonal contraction.
private lemma weighted_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : ι → M κ) (pos : ∀ i, 0 ≤ B i) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, z i • B i‖ ≤ ‖∑ i, B i‖ := by
  classical
  let T : ι → M κ := fun i ↦ CFC.sqrt (B i)
  have gram (i) : (T i)ᴴ * T i = B i := by
    have adj : (T i)ᴴ = T i := (CFC.sqrt_nonneg (B i)).isSelfAdjoint.star_eq
    rw [adj]; exact CFC.sqrt_mul_sqrt_self _ (pos i)
  let X : Matrix (ι × κ) κ ℂ := fun ij k ↦ T ij.1 ij.2 k
  let D : M (ι × κ) := diagonal (fun ij ↦ z ij.1)
  have xx : Xᴴ * X = ∑ i, B i := by
    ext a b; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ congrFun (congrFun (gram i) a) b)
  have xdx : Xᴴ * D * X = ∑ i, z i • B i := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    simp only [D, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [← gram i, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    change star (T i j a) * z i * T i j b = z i * (star (T i j a) * T i j b); ring
  have hd : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]; exact fun ij ↦ hz ij.1
  rw [← xdx, ← xx, l2_opNorm_conjTranspose_mul_self]
  calc _ ≤ (‖Xᴴ‖ * ‖D‖) * ‖X‖ := (l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
       _ ≤ _ := by rw [l2_opNorm_conjTranspose]; exact mul_le_mul_of_nonneg_right
                    (mul_le_of_le_one_right (norm_nonneg _) hd) (norm_nonneg _)

private lemma unitary_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : M ι →ₚ[ℂ] M κ) (U : unitaryGroup ι ℂ) : ‖Φ U.val‖ ≤ ‖Φ 1‖ := by
  classical
  obtain ⟨P, p, z, eq⟩ :=
    exists_unitary_diagonal_of_isStarNormal (isStarNormal_of_mem_unitary U.prop)
  let V : unitaryGroup ι ℂ := ⟨P, p⟩
  let F := Unitary.conjStarAlgAut ℂ (M ι) V
  have eq' : F.symm U.val = diagonal z := eq
  have decomp : F (diagonal z) = U.val := by rw [← eq', F.apply_symm_apply]
  have dz : diagonal z ∈ unitaryGroup ι ℂ := by rw [← eq]; exact (star V * U * V).prop
  have hz (i) : ‖z i‖ ≤ 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp dz) i) i
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] at h
    have b : ‖z i‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [sq_nonneg (‖z i‖ - 1)]
  let E (i : ι) : M ι := single i i 1
  let B (i : ι) := Φ (F (E i))
  have hE (i) : E i = diagonal (Pi.single i 1) := by
    ext a b; by_cases h : a = b <;> by_cases g : a = i <;>
      simp_all [E, single_apply, diagonal_apply, eq_comm]
  have pos (i) : 0 ≤ B i := by
    apply Φ.map_nonneg
    change (P * E i * Pᴴ - 0).PosSemidef
    rw [sub_zero, hE]; apply PosSemidef.mul_mul_conjTranspose_same
    exact PosSemidef.diagonal (fun j ↦ by by_cases g : j = i <;> simp [g])
  have total : ∑ i, B i = Φ 1 := by
    simp only [B, E, ← map_sum, sum_single_one, map_one F]
  have sum : ∑ i, z i • B i = Φ U.val := by
    rw [← decomp, ← sum_single_eq_diagonal]
    simp only [map_sum, B, E]
    apply Finset.sum_congr rfl; intro i _
    rw [← map_smul, ← map_smul, smul_single]; simp
  rw [← sum, ← total]; exact weighted_sum B pos z hz

end PositiveMapNorm

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **A positive matrix map attains its norm at the identity.** If $\Phi$ is a positive
complex-linear map between two finite complex matrix algebras, its induced operator norm equals
$\|\Phi(I)\|$. Both matrix norms are the Euclidean operator norm. Neither unitality nor complete
positivity is assumed.

Source: J.-C. Bourin and E.-Y. Lee, *On the Russo–Dye theorem for positive linear maps*,
Linear Algebra and its Applications 571 (2019), 92–102,
[DOI](https://doi.org/10.1016/j.laa.2019.02.017), read in
[arXiv:1911.10573v1, §1, Theorem 1.1, p. 1](https://arxiv.org/pdf/1911.10573v1#page=1).
They state the contraction bound and identify it as norm attainment at the identity, crediting
B. Russo and H. A. Dye [7] (not read). -/
public theorem positiveLinearMap_opNorm_eq_norm_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Φ : Matrix ι ι ℂ →ₚ[ℂ] Matrix κ κ ℂ) :
    ‖Φ.toLinearMap.toContinuousLinearMap‖ = ‖Φ 1‖ := by
  classical
  let F := Φ.toLinearMap.toContinuousLinearMap
  let C := Metric.closedBall (0 : Matrix κ κ ℂ) ‖Φ 1‖
  have inc : closure (convexHull ℝ (unitary (Matrix ι ι ℂ) : Set (Matrix ι ι ℂ))) ⊆ F ⁻¹' C := by
    apply closure_minimal _ (Metric.isClosed_closedBall.preimage F.continuous)
    apply convexHull_min _
      ((convex_closedBall ..).linear_preimage (F.restrictScalars ℝ).toLinearMap)
    intro U hU; apply mem_closedBall_zero_iff.mpr
    change ‖Φ U‖ ≤ ‖Φ 1‖; exact PositiveMapNorm.unitary_bound Φ ⟨U, hU⟩
  rw [MathlibExt.Analysis.CStarAlgebra.LandmarkWanted.cStarAlgebra_russoDye] at inc
  refine le_antisymm (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun x hx ↦
    mem_closedBall_zero_iff.mp (inc (mem_closedBall_zero_iff.mpr hx.le))) ?_
  have h : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    nontriviality Matrix ι ι ℂ; exact (CStarRing.norm_of_mem_unitary (one_mem _)).le
  exact F.unit_le_opNorm 1 h

end Matrix
