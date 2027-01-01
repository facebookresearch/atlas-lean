/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KyFanTrace
public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The Horodecki CHSH criterion for a fixed two-qubit state

The two largest eigenvalues of the spin-correlation Gram matrix determine the attained maximum
of the absolute CHSH expectation over pairs of local spin directions.

## i. Overview

All four observables are unit-strength, unbiased projective spins. They are not arbitrary
binary measurements; in particular the constant identity observable is not an admissible spin.

## ii. Key results

`TwoQubit.horodecki_chsh_max` is a greatest-element statement for actual Pauli expectations.
`TwoQubit.chsh_violation_iff` gives the strict threshold for violation of the bound two.

## iii. Table of contents

* A. The two-dimensional variational problem
* B. Local spin correlations and the CHSH tuple
* C. The attained maximum and violation criterion

## iv. References

M. J. W. Hall and S. Cheng, *Generalising the Horodecki criterion to nonprojective qubit
observables* (arXiv v3 title), Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in arXiv:2109.09890v3, (1), p. 2,
(3)–(7), p. 3, and §3.1, (8) and its following paragraph, p. 4. The authors attribute the
unit-strength criterion and maximum to R. Horodecki, P. Horodecki and M. Horodecki [7], not
consulted here.
-/

@[expose] public section

open Matrix Complex HermitianMat NormedSpace
open scoped InnerProductSpace
noncomputable section
namespace TwoQubit

/-! ## A. The two-dimensional variational problem -/

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Frame := Matrix (Fin 3) (Fin 2) ℝ
private abbrev col (U : Frame) (j : Fin 2) : V := WithLp.toLp 2 (fun i ↦ U i j)
private abbrev gramH (T : Mat3) : (Tᵀ*T).IsHermitian := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact Matrix.isHermitian_conjTranspose_mul_self _
private def topTwo (T : Mat3) : ℝ :=
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (gramH T)).eigenvalues
    finrank_euclideanSpace_fin
  e 0 + e 1

private lemma entry (U : Frame) (i j : Fin 2) : (Uᵀ*U) i j = inner ℝ (col U i) (col U j) := by
  simp [Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]

private lemma ortho (U : Frame) :
    Uᵀ * U = 1 ↔ ‖col U 0‖ = 1 ∧ ‖col U 1‖ = 1 ∧ inner ℝ (col U 0) (col U 1) = 0 := by
  constructor
  · intro h
    have hdiag (i : Fin 2) : ‖col U i‖ = 1 := by
      have hh := congrFun₂ h i i
      rw [entry, real_inner_self_eq_norm_sq, Matrix.one_apply_eq] at hh
      nlinarith [norm_nonneg (col U i)]
    refine ⟨hdiag _, hdiag _, ?_⟩; rw [← entry, h]; rfl
  · rintro ⟨h0, h1, h⟩; apply Matrix.ext; intro i j; rw [entry]; fin_cases i <;> fin_cases j
    · simp [h0]
    · exact h
    · exact (real_inner_comm ..).trans h
    · simp [h1]

private lemma trace_score (T : Mat3) (U : Frame) : (Uᵀ * (Tᵀ*T) * U).trace =
    ‖T.toEuclideanLin (col U 0)‖^2 + ‖T.toEuclideanLin (col U 1)‖^2 := by
  have h : Uᵀ * (Tᵀ*T) * U = (T*U)ᵀ * (T*U) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h, Matrix.trace, Fin.sum_univ_two]; change ((T*U)ᵀ*(T*U)) 0 0 + ((T*U)ᵀ*(T*U)) 1 1 = _
  rw [entry, entry, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; rfl

private lemma ky (T : Mat3) : IsGreatest {s : ℝ | ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
    s = ‖T.toEuclideanLin u‖^2 + ‖T.toEuclideanLin v‖^2} (topTwo T) := by
  have h := (gramH T).isGreatest_trace (d := 2) (by decide)
  rw [Fin.sum_univ_two] at h
  obtain ⟨⟨U, hU, ht⟩, ub⟩ := h
  obtain ⟨h₀, h₁, h₀₁⟩ := (ortho U).mp hU
  refine ⟨⟨col U 0, col U 1, h₀, h₁, h₀₁, ?_⟩, ?_⟩
  · rw [← trace_score]; exact ht.symm
  · rintro s ⟨u, v, hu, hv, hh, rfl⟩
    let U : Frame := Matrix.of fun i j ↦ if j = 0 then u i else v i
    have h0 : col U 0 = u := by ext i; simp [U]
    have h1 : col U 1 = v := by ext i; simp [U]
    apply ub
    refine ⟨U, (ortho _).mpr (by rw [h0, h1]; exact ⟨hu, hv, hh⟩), ?_⟩; rw [trace_score, h0, h1]

private def dir (x : V) : V := if x = 0 then EuclideanSpace.single 0 1 else NormedSpace.normalize x

private lemma dir_norm (x : V) : ‖dir x‖ = 1 := by
  by_cases h : x = 0 <;> simp [dir, h]

private lemma decomp (x : V) : ‖x‖ • dir x = x := by by_cases h : x = 0 <;> simp [dir, h]

private lemma align (x : V) : inner ℝ (dir x) x = ‖x‖ := by
  conv_lhs => rhs; rw [← decomp x]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, dir_norm]; ring

private lemma perp (v : V) : ∃ u : V, ‖u‖ = 1 ∧ inner ℝ u v = 0 := by
  by_cases h : v 0 = 0 ∧ v 1 = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [EuclideanSpace.inner_single_left, h.1]⟩
  · let w : V := WithLp.toLp 2 ![-v 1, v 0, 0]
    have hn : w ≠ 0 := by
      intro hz; have h0 := congrArg (fun x : V ↦ x 0) hz; have h1 := congrArg (fun x : V ↦ x 1) hz
      exact h ⟨by simpa [w] using h1, by simpa [w] using h0⟩
    use NormedSpace.normalize w; refine ⟨norm_normalize hn, ?_⟩
    rw [NormedSpace.normalize, real_inner_smul_left]
    suffices inner ℝ w v = 0 by rw [this, mul_zero]
    simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

private lemma pair {x y : V} (ho : inner ℝ x y = 0) :
    ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
    ‖x‖ • u = x ∧ ‖y‖ • v = y := by
  by_cases hx : x = 0
  · obtain ⟨u, hu, ho⟩ := perp (dir y); exact ⟨u, dir y, hu, dir_norm _, ho, by simp [hx], decomp _⟩
  by_cases hy : y = 0
  · obtain ⟨v, hv, ho⟩ := perp (dir x)
    exact ⟨dir x, v, dir_norm _, hv, (real_inner_comm ..).trans ho, decomp _, by simp [hy]⟩
  refine ⟨dir x, dir y, dir_norm _, dir_norm _, ?_, decomp _, decomp _⟩
  simp [dir, hx, hy, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, ho]

private def score (T : Mat3) (a c b d : V) : ℝ :=
  inner ℝ a (T.toEuclideanLin (b+d)) + inner ℝ c (T.toEuclideanLin (b-d))

private lemma top_nonneg (T : Mat3) : 0 ≤ topTwo T := by
  obtain ⟨u, v, _, _, _, h⟩ := (ky T).1; rw [h]; positivity

private lemma bound (T : Mat3) (a c b d : V) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    |score T a c b d| ≤ 2*√(topTwo T) := by
  let L := T.toEuclideanLin
  -- The sum and difference of two unit directions are perpendicular.
  let x := b + d
  let y := b - d
  have ho : inner ℝ x y = 0 := by
    simp only [x, y, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq, hb, hd,
      real_inner_comm d b]; ring
  obtain ⟨u, v, hu, hv, huv, hx, hy⟩ := pair ho
  have hky : ‖L u‖^2 + ‖L v‖^2 ≤ topTwo T := (ky T).2 ⟨u, v, hu, hv, huv, rfl⟩
  have hP : ‖x‖^2 + ‖y‖^2 = 4 := by
    rw [show x = b+d from rfl, show y = b-d from rfl,
      norm_add_sq_real, norm_sub_sq_real, hb, hd]; ring
  have hsum : |score T a c b d| ≤ ‖x‖ * ‖L u‖ + ‖y‖ * ‖L v‖ := by
    change |inner ℝ a (L x) + inner ℝ c (L y)| ≤ _
    apply (abs_add_le ..).trans
    have h₁ := abs_real_inner_le_norm a (L x); have h₂ := abs_real_inner_le_norm c (L y)
    rw [ha, one_mul] at h₁; rw [hc, one_mul] at h₂
    apply (add_le_add h₁ h₂).trans_eq
    conv_lhs => rw [← hx, ← hy, map_smul, map_smul, norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  apply hsum.trans
  have hcs : (‖x‖ * ‖L u‖ + ‖y‖ * ‖L v‖)^2 ≤
      (‖x‖^2+‖y‖^2)*(‖L u‖^2+‖L v‖^2) := by
    nlinarith only [sq_nonneg (‖x‖ * ‖L v‖ - ‖y‖ * ‖L u‖)]
  rw [hP] at hcs
  nlinarith [Real.sq_sqrt (top_nonneg T), Real.sqrt_nonneg (topTwo T)]

private lemma attained (T : Mat3) :
    ∃ a c b d : V, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ |score T a c b d| = 2*√(topTwo T) := by
  obtain ⟨u, v, hu, hv, huv, hky⟩ := (ky T).1
  let L := T.toEuclideanLin
  let r := Real.sqrt (topTwo T)
  have hr : r^2 = topTwo T := Real.sq_sqrt (top_nonneg T)
  by_cases hz : r = 0
  · refine ⟨u, v, u, v, hu, hv, hu, hv, le_antisymm (bound _ _ _ _ _ hu hv hu hv) ?_⟩
    change 2*r ≤ _; rw [hz, mul_zero]; exact abs_nonneg _
  let p := ‖L u‖/r; let q := ‖L v‖/r
  have hunit : p^2 + q^2 = 1 := by
    dsimp only [p, q]; field_simp [hz]; nlinarith only [hr, hky]
  let b := p • u + q • v; let d := p • u - q • v
  have hp : ‖p • u‖^2 = p^2 := by simp [norm_smul, hu, Real.norm_eq_abs]
  have hq : ‖q • v‖^2 = q^2 := by simp [norm_smul, hv, Real.norm_eq_abs]
  have ho : inner ℝ (p • u) (q • v) = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, huv]
  have hb : ‖b‖ = 1 := by
    have h : ‖b‖^2 = 1 := by simpa [b, norm_add_sq_real, hp, hq, ho] using hunit
    nlinarith [norm_nonneg b]
  have hd : ‖d‖ = 1 := by
    have h : ‖d‖^2 = 1 := by simpa [d, norm_sub_sq_real, hp, hq, ho] using hunit
    nlinarith [norm_nonneg d]
  refine ⟨dir (L u), dir (L v), b, d, dir_norm _, dir_norm _, hb, hd, ?_⟩
  have hs : b+d = (2*p) • u := by dsimp [b, d]; module
  have ht : b-d = (2*q) • v := by dsimp [b, d]; module
  change |inner ℝ (dir (L u)) (L (b+d)) + inner ℝ (dir (L v)) (L (b-d))| = 2*r
  rw [hs, ht, map_smul, map_smul, real_inner_smul_right, real_inner_smul_right, align, align]
  have hh : 2*p*‖L u‖ + 2*q*‖L v‖ = 2*r := by
    dsimp only [p, q]; field_simp [hz]; nlinarith only [hky, hr]
  rw [hh, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]

/-! ## B. Local spin correlations and the CHSH tuple -/

private abbrev Q := Fin 2
private abbrev qubitPauli (i : Fin 3) : HermitianMat Q ℂ :=
  ⟨PauliMatrix.pauliMatrix (.inr i), PauliMatrix.pauliMatrix_selfAdjoint _⟩

private lemma vectorMatrix_eq_sum (a : V) :
    PauliMatrix.vectorMatrix (fun i ↦ a i) = ∑ i, a i • (qubitPauli i).mat := by
  unfold PauliMatrix.vectorMatrix
  refine Finset.sum_congr rfl ?_
  intro i _
  change (a i : ℂ) • PauliMatrix.pauliMatrix (.inr i) = a i • PauliMatrix.pauliMatrix (.inr i)
  ext j k
  simp [Matrix.smul_apply, Complex.real_smul]

/-- **Spin observable in a real direction.** For the Pauli triple $σ=(X,Y,Z)$ and a real
three-vector $a$, this is $a\cdot σ$. When $a$ is a unit vector, this is a Hermitian involution
with outcomes $+1$ and $-1$. The linear expression is defined without a unit norm assumption.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, (4)–(5), p. 3](https://arxiv.org/pdf/2109.09890v3#page=3), with zero
bias and unit measurement strength for unit directions. -/
noncomputable def spinObservable (a : EuclideanSpace ℝ (Fin 3)) : HermitianMat (Fin 2) ℂ :=
  ⟨PauliMatrix.vectorMatrix (fun i ↦ a i), by
    have h : PauliMatrix.vectorMatrix (fun i ↦ a i) = (∑ i, a i • qubitPauli i).mat := by
      rw [vectorMatrix_eq_sum, mat_finset_sum]
      simp only [mat_smul]
    rw [h]
    exact (∑ i, a i • qubitPauli i).property⟩

/-- **Pauli correlation matrix of a two-qubit state.** Its real entry $T_{ij}$ is the
expectation of $σ_i\otimes σ_j$, with indices in the order $X,Y,Z$ on both sites.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, (6)–(7), p. 3](https://arxiv.org/pdf/2109.09890v3#page=3). -/
noncomputable def pauliCorrelations (ρ : MState (Fin 2 × Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ (i : Fin 3) : HermitianMat (Fin 2) ℂ :=
    ⟨PauliMatrix.pauliMatrix (.inr i), PauliMatrix.pauliMatrix_selfAdjoint _⟩
  Matrix.of fun i j ↦ ρ.exp_val ((σ i).kronecker (σ j))

private lemma spin_mat (a : V) : (spinObservable a).mat = ∑ i, a i • (qubitPauli i).mat :=
  vectorMatrix_eq_sum a

private lemma tensor_expand (a b : V) : (spinObservable a).kronecker (spinObservable b) =
    ∑ i, ∑ j, (a i*b j) • (qubitPauli i).kronecker (qubitPauli j) := by
  apply Subtype.ext
  change ((spinObservable a).kronecker (spinObservable b)).mat =
    (∑ i, ∑ j, (a i*b j) • (qubitPauli i).kronecker (qubitPauli j)).mat
  simp only [kronecker_mat, spin_mat, mat_finset_sum, mat_smul]
  ext ⟨m, n⟩ ⟨p, q⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, mat_apply, real_smul,
    ofReal_mul]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

private lemma corr_eval (ρ : MState (Q × Q)) (a b : V) :
    ρ.exp_val ((spinObservable a).kronecker (spinObservable b)) =
      inner ℝ a ((pauliCorrelations ρ).toEuclideanLin b) := by
  rw [tensor_expand]; simp only [MState.exp_val, inner_sum, real_inner_smul_right]
  change (∑ i, ∑ j, a i*b j*ρ.exp_val ((qubitPauli i).kronecker (qubitPauli j))) = _
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, pauliCorrelations, Finset.mul_sum, mul_left_comm, mul_comm]

/-- **Signed CHSH spin expectation.** For first-site directions $a,c$ and second-site directions
$b,d$, take the expectation of the sum of the tensor observables for $(a,b),(a,d),(c,b)$
minus that for $(c,d)$. For unit directions, the absolute value is the CHSH parameter.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, (1), p. 2](https://arxiv.org/pdf/2109.09890v3#page=2) and (3)–(4), p. 3.
The expression allows arbitrary real directions; the maximum below ranges only over unit ones. -/
noncomputable def spinCHSH (ρ : MState (Fin 2 × Fin 2)) (a c b d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ.exp_val
    ((spinObservable a).kronecker (spinObservable b) +
    (spinObservable a).kronecker (spinObservable d) +
    (spinObservable c).kronecker (spinObservable b) -
    (spinObservable c).kronecker (spinObservable d))

private lemma chsh_eq (ρ : MState (Q × Q)) (a c b d : V) :
    spinCHSH ρ a c b d = score (pauliCorrelations ρ) a c b d := by
  unfold spinCHSH; simp only [MState.exp_val, inner_sub_right, inner_add_right]
  change ρ.exp_val _ + ρ.exp_val _ + ρ.exp_val _ - ρ.exp_val _ = _
  simp only [corr_eval, score, map_add, map_sub, inner_add_right, inner_sub_right]; ring

private lemma spin_sq (a : V) (ha : ‖a‖ = 1) : (spinObservable a).mat ^ 2 = 1 := by
  have hh : (a 0)^2+(a 1)^2+(a 2)^2 = 1 := by
    have hs : ‖a‖^2 = (a 0)^2+(a 1)^2+(a 2)^2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, Real.norm_eq_abs]
    simpa [ha] using hs.symm
  change PauliMatrix.vectorMatrix (fun i ↦ a i) ^ 2 = 1
  rw [pow_two, PauliMatrix.vectorMatrix_sq, Fin.sum_univ_three, hh, one_smul]

open scoped Kronecker in
/-- **Local unit spins form a CHSH tuple.** Each of the four lifted observables is a
self-adjoint involution, and each first-site observable commutes with each second-site one.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, (3)–(5), p. 3](https://arxiv.org/pdf/2109.09890v3#page=3) for tensor
correlations and unit-strength spins. The CHSH tuple identities are proved here. -/
lemma spinCHSHTuple (a c b d : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    IsCHSHTuple ((spinObservable a).mat ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((spinObservable c).mat ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinObservable b).mat)
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinObservable d).mat) := by
  have hj {e : V} (he : ‖e‖ = 1) : (spinObservable e).mat * (spinObservable e).mat = 1 := by
    simpa only [pow_two] using spin_sq e he
  constructor <;> simp only [pow_two, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    hj ha, hj hc, hj hb, hj hd, Matrix.one_kronecker_one, star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, conjTranspose_mat, Matrix.conjTranspose_one]

/-! ## C. The attained maximum and violation criterion -/

/-- **Sum of the two largest spin-correlation Gram eigenvalues.** For the real correlation
matrix $T$ of the state, take the first two eigenvalues of $T^{\mathsf T}T$ in decreasing order,
counting multiplicity.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, (8), p. 4](https://arxiv.org/pdf/2109.09890v3#page=4), where the squared
singular values are identified with these eigenvalues. -/
noncomputable def topTwoCorrelationSum (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  let T := pauliCorrelations ρ
  let h : (Tᵀ * T).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Matrix.isHermitian_conjTranspose_mul_self _
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues finrank_euclideanSpace_fin
  e 0 + e 1

/-- **Horodecki maximum for local spin measurements.** For any two-qubit state with correlation
matrix $T$, the greatest absolute CHSH expectation over all four unit spin directions equals
$2\sqrt{λ_1+λ_2}$, where $λ_1,λ_2$ are the two largest eigenvalues of $T^{\mathsf T}T$. The
greatest value is attained, including when the correlation matrix vanishes.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, §3.1, (8), p. 4](https://arxiv.org/pdf/2109.09890v3#page=4) and the
paragraph following it. Hall and Cheng attribute the projective unit-strength maximum to
R. Horodecki, P. Horodecki and M. Horodecki [7], not consulted here. Constant or biased
measurements are not part of this maximization. -/
theorem horodecki_chsh_max (ρ : MState (Fin 2 × Fin 2)) :
    IsGreatest {s : ℝ | ∃ a c b d : EuclideanSpace ℝ (Fin 3),
      ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ s = |spinCHSH ρ a c b d|}
      (2 * √(topTwoCorrelationSum ρ)) := by
  change IsGreatest _ (2*√(topTwo (pauliCorrelations ρ)))
  obtain ⟨a, c, b, d, ha, hc, hb, hd, h⟩ := attained (pauliCorrelations ρ)
  refine ⟨⟨a, c, b, d, ha, hc, hb, hd, by rw [chsh_eq, h]⟩, ?_⟩
  rintro _ ⟨a, c, b, d, ha, hc, hb, hd, rfl⟩; rw [chsh_eq]; exact bound _ _ _ _ _ ha hc hb hd

/-- **CHSH violation by local spin measurements.** For a fixed two-qubit state, there exist
unit spin directions giving an absolute CHSH expectation strictly larger than two if and only
if the two largest eigenvalues of its spin-correlation Gram matrix sum to more than one.

Source: M. J. W. Hall and S. Cheng, Journal of Physics A: Mathematical and Theoretical 55 (2022),
045301, [DOI](https://doi.org/10.1088/1751-8121/ac44ee), read in
[arXiv:2109.09890v3, §3.1, (8), p. 4](https://arxiv.org/pdf/2109.09890v3#page=4), citing
R. Horodecki, P. Horodecki and M. Horodecki [7]; the original was not consulted here. -/
theorem chsh_violation_iff (ρ : MState (Fin 2 × Fin 2)) :
    (∃ a c b d : EuclideanSpace ℝ (Fin 3),
      ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖d‖ = 1 ∧ 2 < |spinCHSH ρ a c b d|) ↔
      1 < topTwoCorrelationSum ρ := by
  have h := horodecki_chsh_max ρ
  have hsq := Real.sq_sqrt (show 0 ≤ topTwoCorrelationSum ρ from top_nonneg (pauliCorrelations ρ))
  constructor
  · rintro ⟨a, c, b, d, ha, hc, hb, hd, ht⟩
    have hx : |spinCHSH ρ a c b d| ≤ 2 * √(topTwoCorrelationSum ρ) := h.2
      ⟨a, c, b, d, ha, hc, hb, hd, rfl⟩
    nlinarith [Real.sqrt_nonneg (topTwoCorrelationSum ρ)]
  · intro hh; obtain ⟨a, c, b, d, ha, hc, hb, hd, ht⟩ := h.1
    refine ⟨a, c, b, d, ha, hc, hb, hd, ?_⟩
    rw [← ht]; nlinarith [Real.sqrt_nonneg (topTwoCorrelationSum ρ)]

end TwoQubit
