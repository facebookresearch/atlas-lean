/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# Matrix exponential error from approximate eigenpairs

[`MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.matrix_exp_approximate_eigenpairs`](https://github.com/facebookresearch/atlas-lean)
states residual error estimates, Gram-defect identities, the orthogonality criterion, and
conditioning and largest-eigenvalue bounds for an invertible approximate eigenbasis of a
real symmetric negative semidefinite matrix of positive dimension.

## Main results

* [`MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.matrix_exp_approximate_eigenpairs`](https://github.com/facebookresearch/atlas-lean)

The private proof lemmas are:

* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.norm_cfc_matrix`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.norm_exp_negSemidef`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.duhamel`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.norm_exp_diagonal_le`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.residual_bound`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.norm_eq_eigenvalues`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.norm_eq_of_spectrum_eq`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.gram_norm`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.l2_norm_transpose`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.conditioning`.
* `MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted.generator_bound`.

Sources: C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a
Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Section 2 and Method 14
(similarity and eigenvector conditioning). G. H. Golub and
C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press (2013),
Theorem 2.4.1 (real singular value decomposition).
-/

@[expose] public section

namespace MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem norm_cfc_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ‖cfc f A‖ = ‖fun i => f (hA.eigenvalues i)‖ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rfl

private theorem norm_exp_negSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : (-S).PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • S)‖ ≤ 1 := by
  have heq : t • S = (-t) • (-S) := by simp
  rw [heq, hS.isHermitian.exp_smul_eq_cfc, norm_cfc_matrix (-S) hS.isHermitian]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hS.eigenvalues_nonneg i)

private theorem duhamel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S V Λ : Matrix ι ι ℝ) (hV : IsUnit V) (t : ℝ) :
    NormedSpace.exp (t • S) - V * NormedSpace.exp (t • Λ) * V⁻¹ =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • S) *
        (S * V - V * Λ) * NormedSpace.exp (s • Λ) * V⁻¹ := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℝ)
  let F := fun s : ℝ => NormedSpace.exp ((t - s) • S) * V *
    NormedSpace.exp (s • Λ) * V⁻¹
  let D := fun s : ℝ => -(NormedSpace.exp ((t - s) • S) *
    (S * V - V * Λ) * NormedSpace.exp (s • Λ) * V⁻¹)
  have hd (s : ℝ) : HasDerivAt F (D s) s := by
    have hl := (hasDerivAt_exp_smul_const S (t - s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have hr := hasDerivAt_exp_smul_const' Λ s
    convert ((hl.mul_const V).mul hr).mul_const V⁻¹ using 1 <;>
      dsimp [F, D, Function.comp_def];
      simp only [zero_sub, neg_smul, one_smul, neg_mul]; noncomm_ring
  have hc : Continuous D := by
    dsimp [D]
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  have hVI := V.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  dsimp [F, D] at hi
  simp only [zero_smul, NormedSpace.exp_zero, sub_zero, mul_one, sub_self,
    Matrix.mul_assoc, hVI] at hi
  rw [intervalIntegral.integral_neg] at hi
  simpa only [neg_sub, one_mul, Matrix.mul_assoc] using (neg_eq_iff_eq_neg.mp hi).symm

private theorem norm_exp_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (t c : ℝ) (ht : 0 ≤ t) (hd : ∀ i, d i ≤ c) :
    ‖NormedSpace.exp (t • Matrix.diagonal d)‖ ≤ Real.exp (t * c) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.l2_opNorm_diagonal, Pi.exp_def]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd i) ht)

private theorem residual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S V : Matrix ι ι ℝ) (d : ι → ℝ) (hS : (-S).PosSemidef) (hV : IsUnit V)
    (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : ∀ i, d i ≤ c) :
    ‖NormedSpace.exp (t • S) - V * NormedSpace.exp (t • Matrix.diagonal d) * V⁻¹‖ ≤
      t * ‖S * V - V * Matrix.diagonal d‖ * ‖V⁻¹‖ * Real.exp (t * c) := by
  rw [duhamel S V (Matrix.diagonal d) hV]
  have hbound (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
      ‖NormedSpace.exp ((t - s) • S) * (S * V - V * Matrix.diagonal d) *
        NormedSpace.exp (s • Matrix.diagonal d) * V⁻¹‖ ≤
      ‖S * V - V * Matrix.diagonal d‖ * ‖V⁻¹‖ * Real.exp (t * c) := by
    rw [Set.uIoc_of_le ht] at hs
    have hleft := norm_exp_negSemidef S hS (t - s) (sub_nonneg.mpr hs.2)
    have hright := (norm_exp_diagonal_le d s c hs.1.le hd).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hc))
    calc
      _ ≤ ‖NormedSpace.exp ((t - s) • S)‖ * ‖S * V - V * Matrix.diagonal d‖ *
          ‖NormedSpace.exp (s • Matrix.diagonal d)‖ * ‖V⁻¹‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * ‖S * V - V * Matrix.diagonal d‖ * Real.exp (t * c) * ‖V⁻¹‖ := by
        gcongr
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [sub_zero, abs_of_nonneg ht, mul_assoc, mul_comm, mul_left_comm] using hi

private theorem norm_eq_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rfl

private theorem norm_eq_of_spectrum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : spectrum ℝ A = spectrum ℝ B) : ‖A‖ = ‖B‖ := by
  rw [norm_eq_eigenvalues A hA, norm_eq_eigenvalues B hB]
  have hle (h : Set.range hA.eigenvalues ⊆ Set.range hB.eigenvalues) :
      ‖hA.eigenvalues‖ ≤ ‖hB.eigenvalues‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
    rw [← hj]
    exact norm_le_pi_norm _ j
  have heq : Set.range hA.eigenvalues = Set.range hB.eigenvalues := by
    simpa only [hA.spectrum_real_eq_range_eigenvalues,
      hB.spectrum_real_eq_range_eigenvalues] using h
  refine le_antisymm (hle heq.subset) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  obtain ⟨i, hi⟩ := heq.symm.subset ⟨j, rfl⟩
  rw [← hi]
  exact norm_le_pi_norm _ i

private theorem gram_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (hV : IsUnit V) : ‖1 - V * Vᵀ‖ = ‖Vᵀ * V - 1‖ := by
  have hA : (V * Vᵀ - 1).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_conjTranspose_self V).sub Matrix.isHermitian_one
  have hB : (Vᵀ * V - 1).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_conjTranspose_mul_self V).sub Matrix.isHermitian_one
  have hVI := V.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  have hconj : V * (Vᵀ * V - 1) * V⁻¹ = V * Vᵀ - 1 := by
    simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc, hVI]
  obtain ⟨u, hu⟩ := hV
  have hinv : V⁻¹ = (↑u⁻¹ : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_right_inv
    simpa only [hu] using u.mul_inv
  have hspec : spectrum ℝ (V * Vᵀ - 1) = spectrum ℝ (Vᵀ * V - 1) := by
    rw [← hconj, hinv, ← hu]
    exact spectrum.units_conjugate
  rw [norm_sub_rev]
  exact norm_eq_of_spectrum_eq _ _ hA hB hspec

private theorem l2_norm_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) : ‖Vᵀ‖ = ‖V‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose V

private theorem conditioning {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : Matrix ι ι ℝ) (hV : IsUnit V) (he : ‖Vᵀ * V - 1‖ < 1) :
    ‖V‖ ≤ Real.sqrt (1 + ‖Vᵀ * V - 1‖) ∧
    ‖V⁻¹‖ ≤ (Real.sqrt (1 - ‖Vᵀ * V - 1‖))⁻¹ ∧
    ‖V‖ * ‖V⁻¹‖ ≤ Real.sqrt ((1 + ‖Vᵀ * V - 1‖) / (1 - ‖Vᵀ * V - 1‖)) := by
  let e := ‖Vᵀ * V - 1‖
  have he0 : 0 ≤ e := norm_nonneg _
  have he1 : 0 < 1 - e := sub_pos.mpr he
  have hVsq : ‖V‖ ^ 2 ≤ 1 + e := by
    have h := norm_add_le (Vᵀ * V - 1) 1
    have hsq : ‖Vᵀ * V‖ = ‖V‖ ^ 2 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
        Matrix.l2_opNorm_conjTranspose_mul_self V
    have h' : ‖V‖ ^ 2 ≤ e + 1 := by
      simpa only [sub_add_cancel, norm_one, hsq] using h
    exact h'.trans_eq (add_comm e 1)
  have hVI := V.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  have hIdentity : V⁻¹ᵀ * (Vᵀ * V - 1) * V⁻¹ = 1 - V⁻¹ᵀ * V⁻¹ := by
    simp only [mul_sub, sub_mul, mul_one, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      hVI, Matrix.transpose_one, one_mul]
  have hInvsq : ‖V⁻¹‖ ^ 2 ≤ 1 + ‖V⁻¹‖ ^ 2 * e := by
    have hsq : ‖V⁻¹ᵀ * V⁻¹‖ = ‖V⁻¹‖ ^ 2 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
        Matrix.l2_opNorm_conjTranspose_mul_self V⁻¹
    calc
      ‖V⁻¹‖ ^ 2 = ‖1 - (1 - V⁻¹ᵀ * V⁻¹)‖ := by rw [sub_sub_cancel, hsq]
      _ ≤ 1 + ‖V⁻¹ᵀ * (Vᵀ * V - 1) * V⁻¹‖ := by
        rw [hIdentity]
        simpa only [norm_one] using norm_sub_le (1 : Matrix ι ι ℝ) _
      _ ≤ 1 + ‖V⁻¹‖ ^ 2 * e := by
        have h := (norm_mul_le (V⁻¹ᵀ * (Vᵀ * V - 1)) V⁻¹).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le V⁻¹ᵀ (Vᵀ * V - 1)) (norm_nonneg _))
        rw [l2_norm_transpose] at h
        dsimp [e]
        nlinarith
  have hV : ‖V‖ ≤ Real.sqrt (1 + e) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + e by positivity), Real.sqrt_nonneg (1 + e),
      norm_nonneg V]
  have hInv : ‖V⁻¹‖ ≤ (Real.sqrt (1 - e))⁻¹ := by
    have h : ‖V⁻¹‖ * Real.sqrt (1 - e) ≤ 1 := by
      have hs := Real.sq_sqrt he1.le
      nlinarith [sq_nonneg (‖V⁻¹‖ * Real.sqrt (1 - e)), Real.sqrt_nonneg (1 - e)]
    simpa only [one_div] using (le_div_iff₀ (Real.sqrt_pos.mpr he1)).mpr h
  refine ⟨hV, hInv, ?_⟩
  calc
    ‖V‖ * ‖V⁻¹‖ ≤ Real.sqrt (1 + e) * (Real.sqrt (1 - e))⁻¹ :=
      mul_le_mul hV hInv (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + e) / (1 - e)) := by
      rw [Real.sqrt_div (by positivity), div_eq_mul_inv]

private theorem generator_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : Matrix ι ι ℝ) (d : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hd : ∀ i, d i ≤ c)
    (hG : (V * Matrix.diagonal d * Vᵀ).IsHermitian) : hG.lambdaMax ≤ c * ‖V‖ ^ 2 := by
  obtain ⟨i, hi⟩ := hG.exists_eigenvalues_eq_lambdaMax
  rw [← hi, hG.eigenvalues_eq]
  let x : EuclideanSpace ℝ ι := hG.eigenvectorBasis i
  let w : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Vᵀ x
  have hx : ‖x‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i
  have hw : ‖w‖ ≤ ‖V‖ := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) Vᵀ).le_opNorm x
    rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] at h
    have hT : ‖Vᵀ‖ = ‖V‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose V
    simpa only [hT] using h
  have hquad : x.ofLp ⬝ᵥ (V * Matrix.diagonal d * Vᵀ) *ᵥ x.ofLp =
      ∑ j, d j * (w.ofLp j) ^ 2 := by
    change x.ofLp ⬝ᵥ (V * Matrix.diagonal d * Vᵀ) *ᵥ x.ofLp =
      ∑ j, d j * ((Vᵀ *ᵥ x.ofLp) j) ^ 2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [Matrix.mulVec_diagonal, dotProduct, pow_two]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum : (∑ j, d j * (w.ofLp j) ^ 2) ≤ c * ‖w‖ ^ 2 := by
    calc
      _ ≤ ∑ j, c * (w.ofLp j) ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)
      _ = c * ‖w‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
  have hw2 : ‖w‖ ^ 2 ≤ ‖V‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hw
  change x.ofLp ⬝ᵥ (V * Matrix.diagonal d * Vᵀ) *ᵥ x.ofLp ≤ c * ‖V‖ ^ 2
  rw [hquad]
  exact hsum.trans (mul_le_mul_of_nonneg_left hw2 hc)

/-- **Matrix exponential error from approximate eigenpairs.** For a real symmetric negative
semidefinite matrix `S`, an invertible real matrix `V`, and a real diagonal matrix `Λ`, the
similarity approximation `X_A(t) = V exp(tΛ) V⁻¹` and the transpose approximation
`X_B(t) = V exp(tΛ) Vᵀ` satisfy the residual and Gram-defect error bounds below for every
`t ≥ 0`, using the Euclidean operator norm. Their initial values are `I` and `VVᵀ`, and the
two Gram defects have equal norms. Equality `X_B(t) = exp(tVΛVᵀ)` for all `t ≥ 0` is equivalent
to orthogonality of `V`. When the Gram defect has norm less than one, the stated bounds on
`V`, its inverse, and their condition number hold. The largest eigenvalue bounds concern the
generator `VΛVᵀ`. The finite nonempty index type expresses positive dimension, and `Λ` is
parameterized by its real diagonal entries `d`.

Sources: C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a
Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Section 2 and Method 14
(similarity and eigenvector conditioning). G. H. Golub and
C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press (2013),
Theorem 2.4.1 (real singular value decomposition). -/
public theorem matrix_exp_approximate_eigenpairs
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S V : Matrix ι ι ℝ) (d : ι → ℝ)
    (_hS : (-S).PosSemidef) (_hV : IsUnit V) :
    let Λ := Matrix.diagonal d
    let norm₂ := fun A : Matrix ι ι ℝ => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A‖
    let R := S * V - V * Λ
    let E := Vᵀ * V - 1
    let κ := norm₂ V * norm₂ V⁻¹
    let lambdaPlus := max 0 (Finset.univ.sup' Finset.univ_nonempty d)
    let X_A := fun t : ℝ => V * NormedSpace.exp (t • Λ) * V⁻¹
    let X_B := fun t : ℝ => V * NormedSpace.exp (t • Λ) * Vᵀ
    let hG : (V * Λ * Vᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_diagonal d)
    (∀ t : ℝ, 0 ≤ t →
      norm₂ (NormedSpace.exp (t • S) - X_A t) ≤
        t * norm₂ R * norm₂ V⁻¹ * κ * Real.exp (t * lambdaPlus) ∧
      norm₂ (NormedSpace.exp (t • S) - X_B t) ≤
        (t * norm₂ R * norm₂ V⁻¹ + norm₂ E) * κ * Real.exp (t * lambdaPlus)) ∧
    X_A 0 = 1 ∧
    X_B 0 = V * Vᵀ ∧
    norm₂ (1 - V * Vᵀ) = norm₂ E ∧
    ((∀ t : ℝ, 0 ≤ t → X_B t = NormedSpace.exp (t • (V * Λ * Vᵀ))) ↔
      V ∈ Matrix.orthogonalGroup ι ℝ) ∧
    hG.lambdaMax ≤ lambdaPlus * norm₂ V ^ 2 ∧
    (norm₂ E < 1 →
      norm₂ V ≤ Real.sqrt (1 + norm₂ E) ∧
      norm₂ V⁻¹ ≤ (Real.sqrt (1 - norm₂ E))⁻¹ ∧
      κ ≤ Real.sqrt ((1 + norm₂ E) / (1 - norm₂ E)) ∧
      hG.lambdaMax ≤ lambdaPlus * (1 + norm₂ E))
    := by
  classical
  dsimp only
  simp only [Matrix.l2_opNorm_toEuclideanCLM]
  let c := max 0 (Finset.univ.sup' Finset.univ_nonempty d)
  have hc : 0 ≤ c := le_max_left _ _
  have hd (i : ι) : d i ≤ c :=
    (Finset.le_sup' d (Finset.mem_univ i)).trans (le_max_right _ _)
  have hVI := V.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det V).mp _hV)
  have hk : 1 ≤ ‖V‖ * ‖V⁻¹‖ := by
    calc
      1 = ‖(1 : Matrix ι ι ℝ)‖ := norm_one.symm
      _ = ‖V * V⁻¹‖ := by rw [hVI]
      _ ≤ _ := norm_mul_le _ _
  refine ⟨?_, ?_, ?_, gram_norm V _hV, ?_, ?_, ?_⟩
  · intro t ht
    have hA := residual_bound S V d _hS _hV t c ht hc hd
    have hA' : ‖NormedSpace.exp (t • S) - V * NormedSpace.exp (t • diagonal d) * V⁻¹‖ ≤
        t * ‖S * V - V * diagonal d‖ * ‖V⁻¹‖ * (‖V‖ * ‖V⁻¹‖) * Real.exp (t * c) := by
      refine hA.trans ?_
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hk) (Real.exp_pos _).le
    refine ⟨hA', ?_⟩
    have hIdentity : V * NormedSpace.exp (t • diagonal d) * Vᵀ -
        V * NormedSpace.exp (t • diagonal d) * V⁻¹ =
        V * NormedSpace.exp (t • diagonal d) * (Vᵀ * V - 1) * V⁻¹ := by
      simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc, hVI]
    have hB : ‖V * NormedSpace.exp (t • diagonal d) * V⁻¹ -
        V * NormedSpace.exp (t • diagonal d) * Vᵀ‖ ≤
        ‖Vᵀ * V - 1‖ * (‖V‖ * ‖V⁻¹‖) * Real.exp (t * c) := by
      rw [norm_sub_rev, hIdentity]
      calc
        _ ≤ ‖V‖ * ‖NormedSpace.exp (t • diagonal d)‖ * ‖Vᵀ * V - 1‖ * ‖V⁻¹‖ := by
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ ‖V‖ * Real.exp (t * c) * ‖Vᵀ * V - 1‖ * ‖V⁻¹‖ := by
          gcongr
          exact norm_exp_diagonal_le d t c ht hd
        _ = _ := by ring
    calc
      _ = ‖(NormedSpace.exp (t • S) - V * NormedSpace.exp (t • diagonal d) * V⁻¹) +
          (V * NormedSpace.exp (t • diagonal d) * V⁻¹ -
            V * NormedSpace.exp (t • diagonal d) * Vᵀ)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hA' hB
      _ = _ := by ring
  · simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using hVI
  · simp only [zero_smul, NormedSpace.exp_zero, mul_one]
  · constructor
    · intro h
      apply (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr
      simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using h 0 le_rfl
    · intro h t _
      have hInv : V⁻¹ = Vᵀ :=
        Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff ι ℝ).mp h)
      rw [← hInv, ← Matrix.exp_conj V (t • diagonal d) _hV]
      congr 1
      simp only [smul_mul_assoc, mul_smul_comm]
  · exact generator_bound V d c hc hd _
  · intro he
    obtain ⟨hV, hInv, hκ⟩ := conditioning V _hV he
    refine ⟨hV, hInv, hκ, ?_⟩
    have hsq : ‖V‖ ^ 2 ≤ 1 + ‖Vᵀ * V - 1‖ := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖Vᵀ * V - 1‖ by positivity),
        Real.sqrt_nonneg (1 + ‖Vᵀ * V - 1‖), norm_nonneg V]
    exact (generator_bound V d c hc hd _).trans (mul_le_mul_of_nonneg_left hsq hc)

end MathlibExt.Probability.MatrixExponentialApproximateEigenpairsWanted
