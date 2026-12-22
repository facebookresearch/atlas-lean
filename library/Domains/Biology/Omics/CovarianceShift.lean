/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.RankOneShift
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.Matrix.InverseLogDetDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Covariance shift (C-SHIFT) normalization of sample bias in log gene expression

A sample-wide multiplicative bias `W i > 0` distorts the expression `X i n > 0` of every gene `n`
in sample `i`. On the log scale it adds `V i = log (W i)` to every gene, and the empirical
covariance matrix `C` of the true log expressions is recovered from the observed one `C̃` up to a
symmetric rank-two term and a multiple of `1 1ᵀ`. The C-SHIFT method shifts `C̃` to
`A_α = C̃ + α 1ᵀ + 1 αᵀ`, removes the largest multiple `v(α) = 1 / (1ᵀ A_α⁻¹ 1)` of `1 1ᵀ` that
keeps the matrix positive semidefinite, and minimizes the squared Frobenius norm of the result
`C_α = A_α - v(α) 1 1ᵀ` over the `α` with `A_α` positive definite.

## Main definitions

- `shiftMatrix C α`: the matrix `A_α = C + α 1ᵀ + 1 αᵀ`.
- `maxShift C α`: the shift `v(α) = 1 / (1ᵀ A_α⁻¹ 1)`.
- `shiftedCov C α`: the matrix `C_α = A_α - v(α) 1 1ᵀ`.
- `IsNormalization C N`: `N = C_{α*}` for a minimizer `α*` of `‖C_α‖_F²` over the `α` with
  `A_α` positive definite.

## Main results

- `cshift_spec`: for positive expressions `X i n` and biases `W i` and at least one gene, the
  additive bias on the log scale, the covariance identity, the largest rank-one shift of a positive
  definite matrix, the shift `v(α)` and the singularity of `C_α` for each `α` with `A_α` positive
  definite, and, if `C̃` has full rank, a nonempty domain `{α | A_α positive definite}` and the
  convexity and gradient of `α ↦ ‖C_α‖_F²` on it.

## References

E. Chunikhina, P. Logan, Y. Kovchegov, A. Yambartsev, D. Mondal and A. Morgun, *The covariance
shift (C-SHIFT) algorithm for normalizing biological data*, arXiv:2003.12936v1 (2020): Eqs. (1),
(2), (7) and (8), Section I (Proposition 1, Eqs. (9) and (10), Lemma 1 and Theorem 1); published as
*The C-SHIFT algorithm for normalizing covariances*, IEEE/ACM Transactions on Computational Biology
and Bioinformatics 20 (2023), 720–730.
-/

@[expose] public section

namespace Domains.Biology.Omics.CovarianceShift

open Matrix MathlibExt.Probability.FiniteProbability

variable {κ : Type*}

/-- **Shifted matrix** (Chunikhina et al., arXiv:2003.12936v1, Section I). The matrix
`A_α = C + α 1ᵀ + 1 αᵀ`, with `1` the all-ones vector. -/
def shiftMatrix (C : Matrix κ κ ℝ) (α : κ → ℝ) : Matrix κ κ ℝ :=
  C + vecMulVec α 1 + vecMulVec 1 α

variable [Fintype κ] [DecidableEq κ]

/-- **Maximal shift** (Chunikhina et al., arXiv:2003.12936v1, Eq. (10)). The number
`v(α) = 1 / (1ᵀ A_α⁻¹ 1)`, with `A_α = C + α 1ᵀ + 1 αᵀ`. -/
noncomputable def maxShift (C : Matrix κ κ ℝ) (α : κ → ℝ) : ℝ :=
  (1 ⬝ᵥ (shiftMatrix C α)⁻¹ *ᵥ 1)⁻¹

/-- **Shifted covariance** (Chunikhina et al., arXiv:2003.12936v1, Eq. (9)). The matrix
`C_α = A_α - v(α) 1 1ᵀ`, with `A_α = C + α 1ᵀ + 1 αᵀ` and `v(α) = 1 / (1ᵀ A_α⁻¹ 1)`. -/
noncomputable def shiftedCov (C : Matrix κ κ ℝ) (α : κ → ℝ) : Matrix κ κ ℝ :=
  shiftMatrix C α - maxShift C α • vecMulVec 1 1

/-- **C-SHIFT normalized covariance** (Chunikhina et al., arXiv:2003.12936v1, Section I). `N` is a
C-SHIFT normalization of `C` when `N = C_{α*}` for some `α*` with `A_{α*}` positive definite that
minimizes the squared Frobenius norm `‖C_α‖_F² = ∑ n, ∑ m, (C_α n m) ^ 2` over all `α` with `A_α`
positive definite. -/
def IsNormalization (C N : Matrix κ κ ℝ) : Prop :=
  ∃ α ∈ {α | (shiftMatrix C α).PosDef},
    IsMinOn (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) {α | (shiftMatrix C α).PosDef} α ∧
      N = shiftedCov C α

/-! ### Entries and the largest shift -/

omit [Fintype κ] [DecidableEq κ] in
private theorem shiftMatrix_apply (C : Matrix κ κ ℝ) (α : κ → ℝ) (i j : κ) :
    shiftMatrix C α i j = C i j + α i + α j := by
  simp [shiftMatrix]

private theorem shiftedCov_apply (C : Matrix κ κ ℝ) (α : κ → ℝ) (i j : κ) :
    shiftedCov C α i j = C i j + α i + α j - maxShift C α := by
  simp [shiftedCov, shiftMatrix_apply]

omit [Fintype κ] [DecidableEq κ] in
private theorem one_ne_zero' [Nonempty κ] : (1 : κ → ℝ) ≠ 0 := by
  intro h
  have := congrFun h (Classical.arbitrary κ)
  simp at this

omit [DecidableEq κ] in
private theorem sum_sum_eq_dotProduct (A : Matrix κ κ ℝ) :
    ∑ i, ∑ j, A i j = 1 ⬝ᵥ A *ᵥ 1 := by
  simp [dotProduct, mulVec]

/-- On the domain, `v(α)` is the largest shift and `C_α` is singular. -/
private theorem isGreatest_maxShift [Nonempty κ] {C : Matrix κ κ ℝ} {α : κ → ℝ}
    (hα : (shiftMatrix C α).PosDef) :
    IsGreatest {v | (shiftMatrix C α - v • vecMulVec 1 1).PosSemidef} (maxShift C α) ∧
      (shiftedCov C α).det = 0 :=
  hα.isGreatest_posSemidef_sub_smul_vecMulVec one_ne_zero'

/-! ### Convexity -/

omit [DecidableEq κ] in
private theorem sum_sum_sub_sq (A : Matrix κ κ ℝ) (w : ℝ) :
    ∑ n, ∑ m, (A n m - w) ^ 2 =
      ∑ n, ∑ m, A n m ^ 2 - 2 * w * ∑ n, ∑ m, A n m + (Fintype.card κ : ℝ) ^ 2 * w ^ 2 := by
  have h : ∀ n m, (A n m - w) ^ 2 = A n m ^ 2 - 2 * w * A n m + w ^ 2 := fun _ _ => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Below `v(α)`, removing a smaller multiple of `1 1ᵀ` gives a larger Frobenius norm. -/
private theorem sum_sq_le [Nonempty κ] {C : Matrix κ κ ℝ} {α : κ → ℝ}
    (hα : (shiftMatrix C α).PosDef) {w : ℝ}
    (hw : (shiftMatrix C α - w • vecMulVec 1 1).PosSemidef) :
    ∑ n, ∑ m, shiftedCov C α n m ^ 2 ≤ ∑ n, ∑ m, (shiftMatrix C α n m - w) ^ 2 := by
  set A := shiftMatrix C α
  set v := maxShift C α
  obtain ⟨⟨hv, hub⟩, -⟩ := isGreatest_maxShift hα
  have hwv : w ≤ v := hub hw
  have hT : v * (Fintype.card κ : ℝ) ^ 2 ≤ 1 ⬝ᵥ A *ᵥ 1 := by
    have h := (posSemidef_iff_dotProduct_mulVec.mp hv).2 1
    rw [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    simp only [dotProduct_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Pi.one_apply] at h
    nlinarith
  have key : ∑ n, ∑ m, (A n m - w) ^ 2 - ∑ n, ∑ m, shiftedCov C α n m ^ 2 =
      (v - w) * (2 * (1 ⬝ᵥ A *ᵥ 1) - (Fintype.card κ : ℝ) ^ 2 * (v + w)) := by
    have hC : ∀ n m, shiftedCov C α n m = A n m - v := fun n m => by
      simp [A, v, shiftedCov_apply, shiftMatrix_apply]
    simp only [hC, sum_sum_sub_sq, ← sum_sum_eq_dotProduct]
    ring
  nlinarith [mul_nonneg (sub_nonneg.2 hwv) (sub_nonneg.2 hwv)]

omit [Fintype κ] [DecidableEq κ] in
private theorem shiftMatrix_comb (C : Matrix κ κ ℝ) (α β : κ → ℝ) {a b : ℝ} (hab : a + b = 1) :
    shiftMatrix C (a • α + b • β) = a • shiftMatrix C α + b • shiftMatrix C β := by
  ext i j
  simp only [shiftMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-(C i j)) * hab

omit [Fintype κ] [DecidableEq κ] in
/-- The domain `{α | A_α ≻ 0}` is convex. -/
private theorem convex_domain [Finite κ] (C : Matrix κ κ ℝ) :
    Convex ℝ {α | (shiftMatrix C α).PosDef} := by
  have := Fintype.ofFinite κ
  intro α hα β hβ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hα hβ ⊢
  rw [shiftMatrix_comb C α β hab]
  rw [posDef_iff_dotProduct_mulVec] at hα hβ ⊢
  refine ⟨(hα.1.smul (IsSelfAdjoint.all a)).add (hβ.1.smul (IsSelfAdjoint.all b)),
    fun x hx => ?_⟩
  have h1 := hα.2 hx
  have h2 := hβ.2 hx
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using h2
  · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]

/-- `α ↦ ‖C_α‖_F²` is convex on `{α | A_α ≻ 0}`. -/
private theorem convexOn_sum_sq [Nonempty κ] (C : Matrix κ κ ℝ) :
    ConvexOn ℝ {α | (shiftMatrix C α).PosDef} (fun α => ∑ n, ∑ m, shiftedCov C α n m ^ 2) := by
  refine ⟨convex_domain C, fun α hα β hβ a b ha hb hab => ?_⟩
  have hγ := convex_domain C hα hβ ha hb hab
  simp only [Set.mem_ofPred_eq] at hα hβ hγ
  set w := a * maxShift C α + b * maxShift C β
  have hw : (shiftMatrix C (a • α + b • β) - w • vecMulVec 1 1).PosSemidef := by
    have e : shiftMatrix C (a • α + b • β) - w • vecMulVec 1 1 =
        a • (shiftMatrix C α - maxShift C α • vecMulVec 1 1) +
          b • (shiftMatrix C β - maxShift C β • vecMulVec 1 1) := by
      rw [shiftMatrix_comb C α β hab, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]
      abel
    rw [e]
    exact ((isGreatest_maxShift hα).1.1.smul ha).add ((isGreatest_maxShift hβ).1.1.smul hb)
  calc ∑ n, ∑ m, shiftedCov C (a • α + b • β) n m ^ 2
      ≤ ∑ n, ∑ m, (shiftMatrix C (a • α + b • β) n m - w) ^ 2 := sum_sq_le hγ hw
    _ ≤ a • ∑ n, ∑ m, shiftedCov C α n m ^ 2 + b • ∑ n, ∑ m, shiftedCov C β n m ^ 2 := by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
      have e : shiftMatrix C (a • α + b • β) n m - w =
          a * shiftedCov C α n m + b * shiftedCov C β n m := by
        simp only [shiftedCov_apply, shiftMatrix_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, w]
        linear_combination (-(C n m)) * hab
      rw [e]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (shiftedCov C α n m -
        shiftedCov C β n m))]

/-! ### The gradient -/

section Gradient

open scoped Matrix.Norms.Operator

/-- The linear map `α ↦ α 1ᵀ + 1 αᵀ`. -/
private def shiftLin : (κ → ℝ) →ₗ[ℝ] Matrix κ κ ℝ where
  toFun α := vecMulVec α 1 + vecMulVec 1 α
  map_add' x y := by ext i j; simp; ring
  map_smul' c x := by ext i j; simp; ring

/-- The sum of the entries, `M ↦ 1ᵀ M 1`. -/
private def entrySum : Matrix κ κ ℝ →ₗ[ℝ] ℝ where
  toFun M := 1 ⬝ᵥ M *ᵥ 1
  map_add' x y := by simp [add_mulVec]
  map_smul' c x := by simp [smul_mulVec]

/-- Along a line, `v` has derivative `2 v(α) (A_α⁻¹ 1 ⬝ᵥ h)`. -/
private theorem hasDerivAt_maxShift_line [Nonempty κ] {C : Matrix κ κ ℝ} {α : κ → ℝ}
    (hα : (shiftMatrix C α).PosDef) (h : κ → ℝ) :
    HasDerivAt (fun t : ℝ => maxShift C (α + t • h))
      (2 * maxShift C α * ((shiftMatrix C α)⁻¹ *ᵥ 1 ⬝ᵥ h)) 0 := by
  set A := shiftMatrix C α
  set H : Matrix κ κ ℝ := vecMulVec h 1 + vecMulVec 1 h
  have hcurve : ∀ t : ℝ, shiftMatrix C (α + t • h) = A + t • H := fun t => by
    ext i j
    simp [A, H, shiftMatrix_apply]
    ring
  have hA : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A).congr_deriv (by simp)
  have hunit : IsUnit (A + (0 : ℝ) • H) := by simpa using hα.isUnit
  have hinv := Matrix.hasDerivAt_nonsingInv_curve hA hunit
  simp only [zero_smul, add_zero] at hinv
  have hs := (LinearMap.toContinuousLinearMap (entrySum (κ := κ))).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hinv
  set u := A⁻¹ *ᵥ 1
  have hsym : A⁻¹ᵀ = A⁻¹ := hα.inv.isHermitian.eq
  have hs0 : 0 < 1 ⬝ᵥ u := by
    simpa [u] using (posDef_iff_dotProduct_mulVec.mp hα.inv).2 one_ne_zero'
  have hfun : (fun t : ℝ => 1 ⬝ᵥ (shiftMatrix C (α + t • h))⁻¹ *ᵥ 1) =
      ⇑(LinearMap.toContinuousLinearMap (entrySum (κ := κ))) ∘ fun t => (A + t • H)⁻¹ := by
    funext t
    simp [hcurve, entrySum]
  have hs' : HasDerivAt (fun t : ℝ => 1 ⬝ᵥ (shiftMatrix C (α + t • h))⁻¹ *ᵥ 1)
      (-(1 ⬝ᵥ (A⁻¹ * H * A⁻¹) *ᵥ 1)) 0 := by
    rw [hfun]
    convert hs using 1
    change -(1 ⬝ᵥ (A⁻¹ * H * A⁻¹) *ᵥ 1) = entrySum (-A⁻¹ * H * A⁻¹)
    simp [entrySum, neg_mulVec]
  have hv := hs'.inv (by simpa [u] using hs0.ne')
  -- `1ᵀ A⁻¹ H A⁻¹ 1 = uᵀ H u = 2 (1 ⬝ᵥ u) (u ⬝ᵥ h)`.
  have hquad : 1 ⬝ᵥ (A⁻¹ * H * A⁻¹) *ᵥ 1 = 2 * (1 ⬝ᵥ u) * (u ⬝ᵥ h) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hsym]
    simp only [H, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, u]
    rw [dotProduct_comm (A⁻¹ *ᵥ 1) 1, dotProduct_comm h]
    ring
  convert hv using 1
  · funext t
    rfl
  · have hu1 : (1 : κ → ℝ) ⬝ᵥ (shiftMatrix C α)⁻¹ *ᵥ 1 = 1 ⬝ᵥ u := rfl
    simp only [zero_smul, add_zero, hquad, hu1]
    change 2 * (1 ⬝ᵥ u)⁻¹ * (u ⬝ᵥ h) = _
    field_simp

/-- `v` is differentiable on the domain. -/
private theorem differentiableAt_maxShift [Nonempty κ] {C : Matrix κ κ ℝ} {α : κ → ℝ}
    (hα : (shiftMatrix C α).PosDef) : DifferentiableAt ℝ (maxShift C) α := by
  have hA : DifferentiableAt ℝ (shiftMatrix C) α := by
    have : shiftMatrix C = fun β => C + LinearMap.toContinuousLinearMap (shiftLin (κ := κ)) β := by
      funext β
      simp [shiftMatrix, shiftLin, add_assoc]
    rw [this]
    exact (LinearMap.toContinuousLinearMap shiftLin).differentiableAt.const_add C
  have hinv : DifferentiableAt ℝ (fun β => (shiftMatrix C β)⁻¹) α := by
    simp only [nonsing_inv_eq_ringInverse]
    exact hA.inverse hα.isUnit
  have hs : DifferentiableAt ℝ (fun β => 1 ⬝ᵥ (shiftMatrix C β)⁻¹ *ᵥ 1) α :=
    (LinearMap.toContinuousLinearMap (entrySum (κ := κ))).differentiableAt.comp α hinv
  have hs0 : 1 ⬝ᵥ (shiftMatrix C α)⁻¹ *ᵥ 1 ≠ 0 := by
    have := (posDef_iff_dotProduct_mulVec.mp hα.inv).2 (one_ne_zero' (κ := κ))
    simp only [star_trivial] at this
    exact this.ne'
  exact hs.inv hs0

end Gradient

omit [DecidableEq κ] in
/-- The finite sums behind the gradient formula, for a symmetric `C`. -/
private theorem sum_grad (C : Matrix κ κ ℝ) (hC : ∀ n m, C n m = C m n) (α h u : κ → ℝ)
    (v : ℝ) :
    ∑ n, ∑ m, 2 * (C n m + α n + α m - v) * (h n + h m - 2 * v * (u ⬝ᵥ h)) =
      4 * (((Fintype.card κ : ℝ) • α + C *ᵥ 1 + ((1 ⬝ᵥ α) - Fintype.card κ * v) • 1 +
        ((Fintype.card κ : ℝ) ^ 2 * v ^ 2 - (1 ⬝ᵥ C *ᵥ 1) * v -
          2 * Fintype.card κ * (1 ⬝ᵥ α) * v) • u) ⬝ᵥ h) := by
  set M := (Fintype.card κ : ℝ)
  set a := 1 ⬝ᵥ α with ha
  set X : κ → ℝ := fun n => (C *ᵥ 1) n + M * α n + a - M * v
  have hrow : ∀ n, ∑ m, (C n m + α n + α m - v) = X n := fun n => by
    simp only [X, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, M, ha, mulVec, dotProduct, Pi.one_apply, mul_one,
      one_mul]
  have hcol : ∀ m, ∑ n, (C n m + α n + α m - v) = X m := fun m => by
    rw [← hrow m]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hC n m]
    ring
  have hX : ∑ n, X n = (1 ⬝ᵥ C *ᵥ 1) + 2 * M * a - M ^ 2 * v := by
    have h1 : (1 ⬝ᵥ C *ᵥ 1) = ∑ n, (C *ᵥ 1) n := by simp [dotProduct]
    have h2 : a = ∑ n, α n := by simp [ha, dotProduct]
    rw [h1]
    simp only [X, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← h2, M]
    ring
  have hXh : ∑ n, h n * X n = (C *ᵥ 1) ⬝ᵥ h + M * (α ⬝ᵥ h) + (a - M * v) * (1 ⬝ᵥ h) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [X]
    ring
  have hsplit : ∀ n m, 2 * (C n m + α n + α m - v) * (h n + h m - 2 * v * (u ⬝ᵥ h)) =
      2 * h n * (C n m + α n + α m - v) + 2 * h m * (C n m + α n + α m - v) -
        4 * v * (u ⬝ᵥ h) * (C n m + α n + α m - v) := fun n m => by ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun n m => 2 * h m * (C n m + α n + α m - v))]
  simp only [← Finset.mul_sum, hrow, hcol, hX]
  have h2 : ∑ n, 2 * h n * X n = 2 * ∑ n, h n * X n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h2, hXh]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- **Gradient** of `α ↦ ‖C_α‖_F²` on the domain. -/
private theorem gradient_sum_sq [Nonempty κ] {C : Matrix κ κ ℝ} {α : κ → ℝ}
    (hα : (shiftMatrix C α).PosDef) :
    DifferentiableAt ℝ (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) α ∧
      ∀ h, fderiv ℝ (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) α h =
        4 * (((Fintype.card κ : ℝ) • α + C *ᵥ 1 +
          ((1 ⬝ᵥ α) - Fintype.card κ * maxShift C α) • 1 +
          ((Fintype.card κ : ℝ) ^ 2 * maxShift C α ^ 2 - (1 ⬝ᵥ C *ᵥ 1) * maxShift C α -
            2 * Fintype.card κ * (1 ⬝ᵥ α) * maxShift C α) • ((shiftMatrix C α)⁻¹ *ᵥ 1)) ⬝ᵥ h) := by
  have hC : ∀ n m, C n m = C m n := fun n m => by
    have := congrFun (congrFun hα.isHermitian.eq n) m
    simp only [conjTranspose_apply, star_trivial, shiftMatrix_apply] at this
    linarith
  have hv := differentiableAt_maxShift hα
  have hfeq : (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) =
      fun β => ∑ n, ∑ m, (C n m + β n + β m - maxShift C β) ^ 2 := by
    funext β
    simp only [shiftedCov_apply]
  have hdiff : DifferentiableAt ℝ (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) α := by
    rw [hfeq]
    fun_prop
  refine ⟨hdiff, fun h => ?_⟩
  have hγ : HasDerivAt (fun t : ℝ => α + t • h) h 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add α).congr_deriv (by simp)
  have hF : HasFDerivAt (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2)
      (fderiv ℝ (fun β => ∑ n, ∑ m, shiftedCov C β n m ^ 2) α)
      ((fun t : ℝ => α + t • h) 0) := by
    simpa using hdiff.hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hγ
  have hvl := hasDerivAt_maxShift_line hα h
  set v' := 2 * maxShift C α * ((shiftMatrix C α)⁻¹ *ᵥ 1 ⬝ᵥ h)
  have h2 : HasDerivAt (fun t : ℝ => ∑ n, ∑ m, shiftedCov C (α + t • h) n m ^ 2)
      (∑ n, ∑ m, 2 * (C n m + α n + α m - maxShift C α) * (h n + h m - v')) 0 := by
    refine HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun m _ => ?_
    have he : HasDerivAt (fun t : ℝ => shiftedCov C (α + t • h) n m) (h n + h m - v') 0 := by
      simp only [shiftedCov_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (((((hasDerivAt_id (0 : ℝ)).mul_const (h n)).const_add (α n)).const_add
        (C n m)).add (((hasDerivAt_id (0 : ℝ)).mul_const (h m)).const_add (α m))).sub hvl
      convert this using 1
      · funext t
        simp only [id, Pi.add_apply, Pi.sub_apply]
      · ring
    convert he.pow 2 using 1
    simp [shiftedCov_apply]
  rw [h1.unique h2]
  exact sum_grad C hC α h _ _

/-! ### The bias model -/

section Model

variable {ι : Type*} [Fintype ι]

omit [Fintype κ] [DecidableEq κ] in
/-- Under an additive bias `V`, covariances shift by a symmetric rank-two term and a multiple of
`1 1ᵀ`, for every weight. -/
private theorem covMatrix_add_bias (p : ι → ℝ) (Y : ι → κ → ℝ) (V : ι → ℝ) :
    covMatrix p Y = covMatrix p (fun i n => Y i n + V i) +
      vecMulVec (fun n => -covariance p (fun i => Y i n) V) 1 +
      vecMulVec 1 (fun n => -covariance p (fun i => Y i n) V) - variance p V • vecMulVec 1 1 := by
  ext n m
  have hl := covariance_linear_left p (fun i => Y i n) V (fun i => Y i m + V i) 1 1
  have hr1 := covariance_linear_right p (fun i => Y i n) (fun i => Y i m) V 1 1
  have hr2 := covariance_linear_right p V (fun i => Y i m) V 1 1
  simp only [one_mul] at hl hr1 hr2
  simp only [covMatrix_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.one_apply,
    Matrix.smul_apply, smul_eq_mul, mul_one, one_mul]
  rw [hl, hr1, hr2, covariance_self, covariance_comm p V (fun i => Y i m)]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- A covariance matrix under a nonnegative weight is positive semidefinite. -/
private theorem covMatrix_posSemidef [Finite κ] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (Y : ι → κ → ℝ) : (covMatrix p Y).PosSemidef := by
  have := Fintype.ofFinite κ
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_covMatrix]
  · rw [star_trivial]
    have h := covariance_sum_mul_sum p Finset.univ Finset.univ x x (fun n i => Y i n)
      (fun n i => Y i n)
    have hv := variance_nonneg hp (fun i => ∑ n, x n * Y i n)
    rw [← covariance_self, h] at hv
    convert hv using 1
    simp only [dotProduct, mulVec, covMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring

end Model

/-! ### The covariance shift -/

/-- **Covariance shift (C-SHIFT) normalization of sample bias in log gene expression**
(Chunikhina et al., arXiv:2003.12936v1, Eqs. (1), (2), (7) and (8), Proposition 1, Eqs. (9) and
(10), Lemma 1 and Theorem 1). Let `X i n > 0` be the expression of gene `n : κ` in sample `i : ι`,
distorted by a sample-wide multiplicative bias `W i > 0` to the observed expression `W i * X i n`.
Let `Y i n = log (X i n)`, `V i = log (W i)` and `Ỹ i n = log (W i * X i n)`, let `C` and `C̃` be
the empirical covariance matrices (weight `1 / N` on each of the `N` samples) of the true and the
observed log expressions of the `M ≥ 1` genes, and let `â n = -Ĉov(Y n, V)` and `ω̂ = V̂ar(V)`.
With `1` the all-ones vector, `A_α = C̃ + α 1ᵀ + 1 αᵀ`, `v(α) = 1 / (1ᵀ A_α⁻¹ 1)` and
`C_α = A_α - v(α) 1 1ᵀ`:

1. On the log scale `Ỹ i n = Y i n + V i`.
2. `C = C̃ + â 1ᵀ + 1 âᵀ - ω̂ 1 1ᵀ`.
3. For every symmetric positive definite `S`, `v* = 1 / (1ᵀ S⁻¹ 1)` is the largest `v` such that
   `S - v 1 1ᵀ` is positive semidefinite, and `S - v* 1 1ᵀ` is singular.
4. For every `α` with `A_α` positive definite, `v(α)` is the largest `v` such that `A_α - v 1 1ᵀ` is
   positive semidefinite, and `det C_α = 0`.
5. If `C̃` has full rank (`det C̃ ≠ 0`), then `A_0 = C̃` is positive definite, so that the domain
   `{α | A_α positive definite}` is not empty; the squared Frobenius norm
   `α ↦ ‖C_α‖_F² = ∑ n, ∑ m, (C_α n m) ^ 2` is convex on the domain; and at every `α` of the
   domain it is differentiable with gradient `4 g`, where
   `g = M α + C̃ 1 + (a - M v(α)) 1 + (M² v(α)² - c v(α) - 2 M a v(α)) A_α⁻¹ 1`, `a = 1ᵀ α` and
   `c = 1ᵀ C̃ 1`: its derivative at `α` maps `h` to `4 (g ⬝ᵥ h)`. -/
theorem cshift_spec [Nonempty κ] {ι : Type*} [Fintype ι] (X : ι → κ → ℝ) (W : ι → ℝ)
    (hX : ∀ i n, 0 < X i n) (hW : ∀ i, 0 < W i) :
    let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    let Y : ι → κ → ℝ := fun i n => Real.log (X i n)
    let V : ι → ℝ := fun i => Real.log (W i)
    let Yt : ι → κ → ℝ := fun i n => Real.log (W i * X i n)
    let C := covMatrix w Y
    let Ct := covMatrix w Yt
    let a : κ → ℝ := fun n => -covariance w (fun i => Y i n) V
    let ω := variance w V
    (∀ i n, Yt i n = Y i n + V i) ∧
    C = Ct + vecMulVec a 1 + vecMulVec 1 a - ω • vecMulVec 1 1 ∧
    (∀ S : Matrix κ κ ℝ, S.PosDef →
      IsGreatest {v | (S - v • vecMulVec 1 1).PosSemidef} (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ ∧
        (S - (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • vecMulVec 1 1).det = 0) ∧
    (∀ α, (shiftMatrix Ct α).PosDef →
      IsGreatest {v | (shiftMatrix Ct α - v • vecMulVec 1 1).PosSemidef} (maxShift Ct α) ∧
        (shiftedCov Ct α).det = 0) ∧
    (Ct.det ≠ 0 → (shiftMatrix Ct 0).PosDef ∧
      ConvexOn ℝ {α | (shiftMatrix Ct α).PosDef} (fun α => ∑ n, ∑ m, shiftedCov Ct α n m ^ 2) ∧
      ∀ α, (shiftMatrix Ct α).PosDef →
        DifferentiableAt ℝ (fun β => ∑ n, ∑ m, shiftedCov Ct β n m ^ 2) α ∧
        ∀ h, fderiv ℝ (fun β => ∑ n, ∑ m, shiftedCov Ct β n m ^ 2) α h =
          4 * (((Fintype.card κ : ℝ) • α + Ct *ᵥ 1 +
            ((1 ⬝ᵥ α) - Fintype.card κ * maxShift Ct α) • 1 +
            ((Fintype.card κ : ℝ) ^ 2 * maxShift Ct α ^ 2 - (1 ⬝ᵥ Ct *ᵥ 1) * maxShift Ct α -
              2 * Fintype.card κ * (1 ⬝ᵥ α) * maxShift Ct α) •
                ((shiftMatrix Ct α)⁻¹ *ᵥ 1)) ⬝ᵥ h)) := by
  intro w Y V Yt C Ct a ω
  have hYt : ∀ i n, Yt i n = Y i n + V i := fun i n => by
    simp only [Yt, Y, V]
    rw [Real.log_mul (hW i).ne' (hX i n).ne', add_comm]
  have hw : ∀ i, 0 ≤ w i := fun _ => by positivity
  refine ⟨hYt, ?_, fun S hS => hS.isGreatest_posSemidef_sub_smul_vecMulVec one_ne_zero',
    fun α hα => isGreatest_maxShift hα, fun hdet => ⟨?_, convexOn_sum_sq Ct,
      fun α hα => gradient_sum_sq hα⟩⟩
  · have hfun : Yt = fun i n => Y i n + V i := funext fun i => funext fun n => hYt i n
    simp only [C, Ct, a, ω, hfun]
    exact covMatrix_add_bias w Y V
  · have h0 : shiftMatrix Ct 0 = Ct := by simp [shiftMatrix]
    rw [h0]
    exact (covMatrix_posSemidef hw Yt).posDef_iff_det_ne_zero.mpr hdet

end Domains.Biology.Omics.CovarianceShift
