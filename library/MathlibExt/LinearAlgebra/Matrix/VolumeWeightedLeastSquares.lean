/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! # Least squares as a determinant-weighted mean of square subsystems

Cauchy–Binet gives the total weight as a Gram determinant. Applying it once more with a
single column replaced by the response gives each numerator. A singular square subsystem
has zero weight, so Cramer's rule is needed only for the nonsingular subsystems.
-/

public section

open Set.powersetCard

namespace Matrix

private lemma weighted_cramer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (i : Fin d) : M.det * (M.updateCol i v).det = M.det ^ 2 * (M⁻¹ *ᵥ v) i := by
  by_cases hz : M.det = 0
  · simp [hz]
  · have eq := congrFun (det_smul_inv_mulVec_eq_cramer M v (isUnit_iff_ne_zero.mpr hz)) i
    change M.det * (M⁻¹ *ᵥ v) i = (M.updateCol i v).det at eq
    rw [← eq, pow_two, mul_assoc]

/-- **Least squares is the squared-volume weighted mean of square interpolation solutions.**
Let $A$ have $n$ rows and $d$ linearly independent columns, and let $b$ be the response.
For each $d$-element row set $S$, write $A_S,b_S$ for the restriction in increasing row
order. The sum $Z$ of the weights $\det(A_S)^2$ is positive. Then $A^\dagger b$ is the sum
of $\det(A_S)^2 A_S^{-1} b_S$ divided by $Z$. A singular subsystem contributes zero; there
is no general-position assumption.

Source: M. Dereziński and M. K. Warmuth, *Unbiased estimates for linear regression via volume
sampling*, Advances in Neural Information Processing Systems 30 (2017), 3084–3093, §3.1,
Corollary 2 (PDF pp. 3–4) and §4, Proposition 7 (PDF p. 6),
(https://papers.nips.cc/paper/2017/file/54e36c5ff5f6a1802925ca009f3ebb68-Paper.pdf).
This is the $s=d$ case of their unbiasedness identity with the design transposed. -/
theorem moorePenrose_mulVec_eq_volume_weighted_mean {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : A.rank = d) (b : Fin n → ℝ) :
    let rows := fun s : Set.powersetCard (Fin n) d ↦ ofFinEmbEquiv.symm s
    let M := fun s ↦ A.submatrix (rows s) id
    let Z := ∑ s, (M s).det ^ 2
    0 < Z ∧ A.moorePenrose *ᵥ b = Z⁻¹ • ∑ s, (M s).det ^ 2 • ((M s)⁻¹ *ᵥ (b ∘ rows s)) := by
  intro rows M Z
  let G := Aᵀ * A
  let w := A.moorePenrose *ᵥ b
  have zr : G.det = Z := by
    have gram := gram_det_eq_sum_minors Aᵀ
    rw [transpose_transpose] at gram
    refine gram.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    change ((M s)ᵀ.det) ^ 2 = (M s).det ^ 2
    rw [det_transpose]
  have top : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, show G = Aᵀ * A from rfl, rank_transpose_mul_self, hA,
      Module.finrank_pi, Fintype.card_fin]
  have unit : IsUnit G := mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp top)
  have pos : 0 < Z := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ sq_nonneg _) ?_
    rw [← zr]; exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit)).symm
  have pen := isMoorePenroseInverse_moorePenrose A
  have normal : G *ᵥ w = Aᵀ *ᵥ b := by
    have eq := congrArg transpose pen.1
    rw [transpose_mul, pen.2.2.1, ← Matrix.mul_assoc] at eq
    change G *ᵥ (A.moorePenrose *ᵥ b) = _; rw [mulVec_mulVec, eq]
  have coord (i : Fin d) : Z * w i = ∑ s, (M s).det ^ 2 * ((M s)⁻¹ *ᵥ (b ∘ rows s)) i := by
    have cr : G.cramer (G *ᵥ w) = G.det • w := by
      rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have e := congrFun cr i
    change (G.updateCol i (G *ᵥ w)).det = G.det * w i at e
    rw [← zr, ← e, normal, show G = Aᵀ * A from rfl, ← mul_updateCol, det_mul_eq_sum_minors]
    apply Finset.sum_congr rfl; intro s _
    have upd : (A.updateCol i b).submatrix (rows s) id = (M s).updateCol i (b ∘ rows s) := by
      ext k l; by_cases hl : l = i <;> simp [hl, M, submatrix_apply]
    change (M s)ᵀ.det * ((A.updateCol i b).submatrix (rows s) id).det = _
    rw [det_transpose, upd]; exact weighted_cramer _ _ _
  refine ⟨pos, ?_⟩; funext i
  change w i = Z⁻¹ * _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ← coord, inv_mul_cancel_left₀ pos.ne']

end Matrix
