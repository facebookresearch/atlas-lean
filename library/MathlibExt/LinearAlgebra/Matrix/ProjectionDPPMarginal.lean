/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! # Inclusion probabilities for volume sampling of row bases

Mark the rows of a fixed set $T$ by the factor $1+x$. In the Cauchy–Binet expansion the
coefficient of degree $|T|$ keeps precisely the bases containing every marked row. Factoring
the Gram matrix and using the rectangular determinant identity identifies this coefficient
with the principal minor of the orthogonal projection onto the column space.
-/

public section

open Set.powersetCard Polynomial

namespace Matrix
namespace BasisMarginal

variable {n d : ℕ}

private noncomputable abbrev rows (s : Set.powersetCard (Fin n) d) := ofFinEmbEquiv.symm s
private noncomputable abbrev weight (A : Matrix (Fin n) (Fin d) ℝ)
    (s : Set.powersetCard (Fin n) d) : ℝ :=
  (A.submatrix (rows s) id).det ^ 2

private lemma count_rows (s : Set.powersetCard (Fin n) d) (T : Finset (Fin n)) :
    (Finset.univ.filter (fun i ↦ rows s i ∈ T)).card = (T ∩ s.val).card := by
  classical
  apply Finset.card_bij (fun i _ ↦ rows s i)
  · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
      (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩⟩
  · intro a _ b _ hab; exact (rows s).injective hab
  · intro i hi; obtain ⟨a, ha⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr
      (Finset.mem_inter.mp hi).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ (Finset.mem_inter.mp hi).1⟩, ha⟩

private lemma marked (A : Matrix (Fin n) (Fin d) ℝ) (T : Finset (Fin n)) (x : ℝ) :
    let R := A.submatrix (fun i : T ↦ (i : Fin n)) id
    (Aᵀ * A + x • (Rᵀ * R)).det = ∑ s, weight A s * (1 + x) ^ (T ∩ s.val).card := by
  classical
  intro R
  let v := fun i : Fin n ↦ if i ∈ T then 1 + x else 1
  let B : Matrix (Fin n) (Fin d) ℝ := of fun i j ↦ v i * A i j
  have gram : Aᵀ * B = Aᵀ * A + x • (Rᵀ * R) := by
    ext i j
    change (∑ k, A k i * (v k * A k j)) = (∑ k, A k i * A k j) + x * ∑ k : T, A k.val i * A k.val j
    have attach : (∑ k : T, A k.val i * A k.val j) = ∑ k ∈ T, A k i * A k j :=
      Finset.sum_attach T (fun k ↦ A k i * A k j)
    rw [attach, Finset.mul_sum,
      ← Finset.sum_ite_mem_eq T (fun k ↦ x * (A k i * A k j)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; by_cases hk : k ∈ T <;> simp [v, hk]; ring
  rw [← gram, det_mul_eq_sum_minors]; apply Finset.sum_congr rfl; intro s _
  let M := A.submatrix (rows s) id
  have scale : B.submatrix (rows s) id = diagonal (v ∘ rows s) * M := by
    ext i j; rw [diagonal_mul]; rfl
  change Mᵀ.det * (B.submatrix (rows s) id).det = M.det ^ 2 * _
  rw [det_transpose, scale, det_mul, det_diagonal]
  have prod : ∏ i, v (rows s i) = (1 + x) ^ (T ∩ s.val).card := by
    dsimp only [v]; rw [← Finset.prod_filter, Finset.prod_const, count_rows]
  simp only [Function.comp_apply, prod]; ring

private lemma top_coeff {t : Type*} [Fintype t] [DecidableEq t] (K : Matrix t t ℝ) :
    (det (1 + (X : ℝ[X]) • K.map C)).coeff (Fintype.card t) = K.det := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, ← Finset.card_univ,
    Finset.powersetCard_self, Finset.sum_singleton]
  let e : (Finset.univ : Finset t) ≃ t :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact det_submatrix_equiv_self e K

end BasisMarginal

open BasisMarginal in
/-- **Volume-sampled row bases have determinantal inclusion probabilities.**
For a full-column-rank real design $A$, give each set $S$ of $d$ rows weight $\det(A_S)^2$.
For any fixed set $T$ of rows, the sum of the weights of the bases containing $T$, divided
by $\det(A^TA)$, equals the principal minor $\det(K_{T,T})$ of the column-space projection
$K=A(A^TA)^{-1}A^T$. Singular row selections have zero weight.

Source: M. Dereziński and M. W. Mahoney, *Determinantal Point Processes in Randomized Numerical
Linear Algebra*, Notices of the American Mathematical Society 68 (2021), 34–45,
doi:10.1090/noti2202; read in arXiv:2005.03185v1 (https://arxiv.org/pdf/2005.03185v1), §3,
Definition 2, p. 5 and Remark 1, p. 6 (inclusion law, squared-volume weights and projection
kernel); the full-rank kernel formula follows Theorem 8 on p. 10. The normalization as a Gram
determinant is obtained here by Cauchy–Binet. -/
theorem volume_basis_inclusion_eq_det_projection {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : A.rank = d) (T : Finset (Fin n)) :
    let K := A * (Aᵀ * A)⁻¹ * Aᵀ
    (∑ s : Set.powersetCard (Fin n) d, if T ⊆ s.val then
      (A.submatrix (ofFinEmbEquiv.symm s) id).det ^ 2 else 0) / (Aᵀ * A).det =
      (K.submatrix (fun i : T ↦ (i : Fin n)) (fun i : T ↦ (i : Fin n))).det := by
  classical
  intro K
  let G := Aᵀ * A
  let R := A.submatrix (fun i : T ↦ (i : Fin n)) id
  let H := R * G⁻¹ * Rᵀ
  have top : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, show G = Aᵀ * A from rfl, rank_transpose_mul_self, hA, Module.finrank_pi,
      Fintype.card_fin]
  have unit : IsUnit G := mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp top)
  have detUnit := (isUnit_iff_isUnit_det _).mp unit
  have gen (x : ℝ) : (∑ s, weight A s * (1 + x) ^ (T ∩ s.val).card) =
      G.det * (1 + x • H).det := by
    rw [← marked]
    have factor : G + x • (Rᵀ * R) = G * (1 + (G⁻¹ * Rᵀ) * (x • R)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G,
        mul_nonsing_inv _ detUnit, Matrix.one_mul, Matrix.mul_smul]
    rw [factor, det_mul, det_one_add_mul_comm, Matrix.smul_mul, ← Matrix.mul_assoc]
  have pol : (∑ s, C (weight A s) * (1 + X : ℝ[X]) ^ (T ∩ s.val).card) =
      C G.det * (1 + (X : ℝ[X]) • H.map C).det := by
    apply Polynomial.funext; intro x
    have ev : eval x (1 + (X : ℝ[X]) • H.map C).det = (1 + x • H).det := by
      change (evalRingHom x) _ = _; rw [RingHom.map_det]; congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, coe_evalRingHom, map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, X_mul_C, eval_add, eval_mul, eval_C, eval_X,
        mul_comm (H i j) x, Matrix.one_apply]
      by_cases e : i = j <;> simp [e]
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, ev] using
      gen x
  have same := congrArg (fun p : ℝ[X] ↦ p.coeff T.card) pol
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow] at same
  have topH : (1 + (X : ℝ[X]) • H.map C).det.coeff T.card = H.det := by
    simpa only [Fintype.card_coe] using top_coeff H
  rw [topH] at same
  apply (div_eq_iff (isUnit_iff_ne_zero.mp detUnit)).mpr
  change _ = H.det * G.det
  rw [mul_comm, ← same]; apply Finset.sum_congr rfl; intro s _
  by_cases sub : T ⊆ s.val
  · rw [ite_eq_left sub, Finset.inter_eq_left.mpr sub, Nat.choose_self, Nat.cast_one, mul_one]
  · have lt : (T ∩ s.val).card < T.card := by
      by_contra! hn
      have e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : T ∩ s.val ⊆ T) hn
      exact sub (Finset.inter_eq_left.mp e)
    rw [ite_eq_right sub, Nat.choose_eq_zero_of_lt lt, Nat.cast_zero, mul_zero]

end Matrix
