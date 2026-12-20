/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Oversampled column subsets for low-rank approximation

We compare weighted column projections to selecting coordinates in the right singular basis.
The total Gram weight is basis independent, as is its derivative along the curve $G+tG^2$.
The derivative is exactly the weighted captured energy. In spectral coordinates the residual
energy then reduces to a counting inequality for products of squared singular values.

The tail of squared singular values after the largest $k$ is the optimal squared rank-$k$
Frobenius error, by `Matrix.EckartYoungFrobenius.isLeast_frobSq_sub`.
-/

public section

namespace Matrix
namespace ColumnSelection

open EckartYoungFrobenius

variable {m n : ℕ}
private abbrev gram (A : Matrix (Fin m) (Fin n) ℝ) := Aᵀ * A
private abbrev corner {ι : Type*} (G : Matrix ι ι ℝ) (S : Finset ι) :=
  G.submatrix (fun j : S ↦ (j : ι)) (fun j : S ↦ (j : ι))
private abbrev cols (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :=
  A.submatrix id (fun j : S ↦ (j : Fin n))
private noncomputable abbrev lam (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :=
  A.toEuclideanLin.singularValues i.val ^ 2
private abbrev subs (n r : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard r

private lemma principal_sum {r : ℕ} (hr : r ≤ n) {G H : Matrix (Fin n) (Fin n) ℝ}
    (eq : G.charpoly = H.charpoly) :
    ∑ S ∈ subs n r, (corner G S).det = ∑ S ∈ subs n r, (corner H S).det := by
  have le : r ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hr
  have e := G.charpoly_coeff_eq_sum_minors r le
  rw [eq, H.charpoly_coeff_eq_sum_minors r le] at e
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) e).symm

-- Orthogonal diagonalization of the entire Gram perturbation, with Mathlib's singular order.
private lemma spectral_curve (A : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) :
    (gram A + x • (gram A * gram A)).charpoly =
      (diagonal fun i ↦ lam A i * (1 + x * lam A i)).charpoly := by
  let F := A.toEuclideanLin
  let L := F.adjoint ∘ₗ F
  let hL := F.isSymmetric_adjoint_comp_self
  let b := (hL.eigenvectorBasis finrank_euclideanSpace_fin).toBasis
  have g : (gram A).toEuclideanLin = L := by
    change (Aᵀ * A).toLpLin 2 2 = _
    rw [toLpLin_mul 2 2 2]; exact congrArg (· ∘ₗ F) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        toEuclideanLin_conjTranspose_eq_adjoint A)
  have diag : L.toMatrix b b = diagonal (lam A) := by
    rw [show L.toMatrix b b = _ from hL.toMatrix_eigenvectorBasis finrank_euclideanSpace_fin]
    congr 1; funext i; exact (F.sq_singularValues_fin finrank_euclideanSpace_fin i).symm
  let M := gram A + x • (gram A * gram A)
  have cp : M.charpoly = M.toEuclideanLin.charpoly := by
    let t := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    simpa only [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, t] using
      M.toEuclideanLin.charpoly_toMatrix t
  change M.charpoly = _
  rw [cp, ← LinearMap.charpoly_toMatrix _ b]
  have rep : M.toEuclideanLin = L + x • (L ∘ₗ L) := by
    simp only [M, map_add, map_smul, ← g]; congr 2; exact toLpLin_mul 2 2 2 _ _
  rw [rep, map_add, map_smul, LinearMap.toMatrix_comp b b b, diag, diagonal_mul_diagonal]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]; ring

private lemma trace_gram (A : Matrix (Fin m) (Fin n) ℝ) : frobSq A = (gram A).trace := by
  rw [frobSq, Finset.sum_comm]; simp only [gram, trace, diag_apply, Matrix.mul_apply,
    transpose_apply, pow_two]

private lemma capture (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    let G := gram A
    let B := corner G S
    let C := cols A S
    B.det * frobSq (A - C * C.moorePenrose * A) =
      B.det * G.trace - (B.adjugate * corner (G * G) S).trace := by
  intro G B C
  let P := C * C.moorePenrose
  have pen := isMoorePenroseInverse_moorePenrose C
  have pp : P * P = P := by change (C * C.moorePenrose) * (C * C.moorePenrose) = _
                            rw [← Matrix.mul_assoc, pen.1]
  have pt : Pᵀ = P := pen.2.2.1
  have capt : gram (A - P * A) = G - Aᵀ * P * A := by
    simp only [gram, transpose_sub, transpose_mul, pt, Matrix.sub_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P A, pp]; change _ = Aᵀ * A - _; abel
  have normal : B * C.moorePenrose = Cᵀ := by
    have eq := congrArg transpose pen.1
    rwa [transpose_mul, pen.2.2.1, ← Matrix.mul_assoc] at eq
  have adj : B.adjugate * Cᵀ = B.det • C.moorePenrose := by
    calc _ = B.adjugate * (B * C.moorePenrose) := by rw [normal]
         _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have sub : corner (G * G) S = (Cᵀ * A) * (Aᵀ * C) := by rfl
  have e : (B.adjugate * corner (G * G) S).trace = B.det * (Aᵀ * P * A).trace := by
    rw [sub, ← Matrix.mul_assoc B.adjugate (Cᵀ * A), ← Matrix.mul_assoc B.adjugate Cᵀ, adj,
      Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm]
    simp only [P, Matrix.mul_assoc]
  change B.det * frobSq (A - P * A) = _
  rw [trace_gram, capt, trace_sub, e, mul_sub]

private lemma weights (A : Matrix (Fin m) (Fin n) ℝ) {r : ℕ} (hr : r ≤ n) (x : ℝ) :
    ∑ S ∈ subs n r, (corner (gram A + x • (gram A * gram A)) S).det =
      ∑ S ∈ subs n r, (∏ i ∈ S, lam A i) * ∏ i ∈ S, (1 + x * lam A i) := by
  rw [principal_sum hr (spectral_curve A x)]; apply Finset.sum_congr rfl; intro S _
  have e : corner (diagonal fun i ↦ lam A i * (1 + x * lam A i)) S =
      diagonal (fun j : S ↦ lam A j.val * (1 + x * lam A j.val)) := by
    ext i j; change (if i.val = j.val then _ else 0) = if i = j then _ else 0
    simp only [Subtype.val_inj]
  rw [e, det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_attach S (fun i ↦ lam A i * (1 + x * lam A i))

open scoped Matrix.Norms.Elementwise in
private lemma det_slope {ι : Type*} [Fintype ι] [DecidableEq ι] (B D : Matrix ι ι ℝ) :
    HasDerivAt (fun x : ℝ ↦ (B + x • D).det) (B.adjugate * D).trace 0 := by
  have h : HasDerivAt (fun x : ℝ ↦ B + x • D) D 0 := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add B
  have hd : DifferentiableAt ℝ (fun x : ℝ ↦ (B + x • D).det) 0 :=
    DifferentiableAt.matrix_det (by
      intro i j; change DifferentiableAt ℝ (fun x : ℝ ↦ B i j + x * D i j) 0; fun_prop)
  apply hd.hasDerivAt.congr_deriv
  rw [deriv_det_eq_trace_adjugate_mul _ 0 h.differentiableAt]
  erw [h.deriv]; rw [zero_smul, add_zero]

private lemma product_slope (l : Fin n → ℝ) (S : Finset (Fin n)) :
    HasDerivAt (fun x : ℝ ↦ (∏ i ∈ S, l i) * ∏ i ∈ S, (1 + x * l i))
      ((∏ i ∈ S, l i) * ∑ i ∈ S, l i) 0 := by
  apply HasDerivAt.const_mul
  have h (i : Fin n) : HasDerivAt (fun x : ℝ ↦ 1 + x * l i) (l i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l i)).const_add 1
  simpa only [zero_mul, add_zero, Finset.prod_const_one, one_smul] using
    HasDerivAt.fun_finsetProd (u := S) (fun i _ ↦ h i)

private lemma residual_sum (A : Matrix (Fin m) (Fin n) ℝ) {r : ℕ} (hr : r ≤ n) :
    ∑ S ∈ subs n r, (corner (gram A) S).det *
      frobSq (A - cols A S * (cols A S).moorePenrose * A) =
    ∑ S ∈ subs n r, (∏ i ∈ S, lam A i) * ∑ j ∈ Finset.univ \ S, lam A j := by
  let G := gram A
  let Z := fun S ↦ (corner G S).det
  let p := fun S : Finset (Fin n) ↦ ∏ i ∈ S, lam A i
  have mass : ∑ S ∈ subs n r, Z S = ∑ S ∈ subs n r, p S := by
    simpa only [zero_smul, add_zero, zero_mul, Finset.prod_const_one, mul_one] using weights A hr 0
  have actual := HasDerivAt.fun_sum (u := subs n r) (fun S _ ↦
    det_slope (corner G S) (corner (G * G) S))
  have spec := HasDerivAt.fun_sum (u := subs n r) (fun S _ ↦ product_slope (lam A) S)
  have ident : (fun x : ℝ ↦ ∑ S ∈ subs n r, (corner G S + x • corner (G * G) S).det) =
      (fun x : ℝ ↦ ∑ S ∈ subs n r, p S * ∏ i ∈ S, (1 + x * lam A i)) := funext (weights A hr)
  rw [ident] at actual
  have slope := actual.unique spec
  have tr : G.trace = ∑ i, lam A i := by
    have eq := spectral_curve A 0
    simp only [zero_smul, add_zero, zero_mul, mul_one] at eq
    rw [trace_eq_neg_charpoly_nextCoeff, eq, ← trace_eq_neg_charpoly_nextCoeff, trace_diagonal]
  simp_rw [capture]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass, slope, tr, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _
  rw [← mul_sub, ← Finset.sum_sdiff (Finset.subset_univ S) (f := lam A), add_sub_cancel_right]

-- Count a marked entry in an (r + 1)-subset by deleting it, for any prescribed mark weight.
private lemma extend_sum (r : ℕ) (p : Finset (Fin n) → ℝ) (w : Fin n → ℝ) :
    (∑ S ∈ subs n r, ∑ j ∈ Finset.univ \ S, p (insert j S) * w j) =
      ∑ T ∈ subs n (r + 1), p T * ∑ j ∈ T, w j := by
  classical
  have byIndex (j : Fin n) : (∑ S ∈ subs n r, if j ∉ S then p (insert j S) * w j else 0) =
      ∑ T ∈ subs n (r + 1), if j ∈ T then p T * w j else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (insert j) (fun T ↦ T.erase j)
    · intro S h; obtain ⟨hS, hj⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp⟩
      rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.mp hS).2]
    · intro T h; obtain ⟨hT, hj⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp⟩
      rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.mp hT).2]; omega
    · intro S h; exact Finset.erase_insert (Finset.mem_filter.mp h).2
    · intro T h; exact Finset.insert_erase (Finset.mem_filter.mp h).2
    · intros; rfl
  have masks (S : Finset (Fin n)) (f : Fin n → ℝ) :
      (∑ j ∈ Finset.univ \ S, f j) = ∑ j, if j ∉ S then f j else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext; simp
  simp_rw [masks]; rw [Finset.sum_comm]; simp_rw [byIndex]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro T _; rw [Finset.sum_ite_mem_eq, Finset.mul_sum]

private lemma spectral_bound (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) {k r : ℕ} (kr : k ≤ r)
    (head : Finset (Fin n)) (hc : head.card = k) :
    (∑ S ∈ subs n r, (∏ i ∈ S, l i) * ∑ j ∈ Finset.univ \ S, l j) ≤
      (∑ S ∈ subs n r, ∏ i ∈ S, l i) *
        (((r + 1 : ℝ) / ((r + 1 - k : ℕ) : ℝ)) * ∑ j ∈ Finset.univ \ head, l j) := by
  classical
  let p := fun S : Finset (Fin n) ↦ ∏ i ∈ S, l i
  have hp (S) : 0 ≤ p S := Finset.prod_nonneg fun i _ ↦ hl i
  have extprod (S : Finset (Fin n)) (w : Fin n → ℝ) :
      (∑ j ∈ Finset.univ \ S, p (insert j S) * w j) =
        p S * ∑ j ∈ Finset.univ \ S, l j * w j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
    rw [show p (insert j S) = l j * p S from Finset.prod_insert (Finset.mem_sdiff.mp hj).2]; ring
  have count := extend_sum r p (fun _ ↦ 1)
  simp_rw [extprod] at count
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at count
  have count' : (∑ S ∈ subs n r, p S * ∑ j ∈ Finset.univ \ S, l j) =
      (r + 1 : ℝ) * ∑ T ∈ subs n (r + 1), p T := by
    rw [count, Finset.mul_sum]; apply Finset.sum_congr rfl; intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]; push_cast; ring
  let w := fun j : Fin n ↦ if j ∉ head then (1 : ℝ) else 0
  have nmarks (T : Finset (Fin n)) : (∑ j ∈ T, w j) = (T \ head).card := by
    simp only [w, Finset.sum_boole, Finset.sdiff_eq_filter]
  have tail := (extend_sum r p w).symm
  simp_rw [nmarks, extprod] at tail
  have tailLe (S : Finset (Fin n)) : (∑ j ∈ Finset.univ \ S, l j * w j) ≤
      ∑ j ∈ Finset.univ \ head, l j := by
    calc _ ≤ ∑ j, l j * w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
           intro j _ _; by_cases h : j ∈ head <;> simp [w, h, hl])
         _ = _ := by
           simp only [w, Finset.sdiff_eq_filter, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have le : ((r + 1 - k : ℕ) : ℝ) * (∑ T ∈ subs n (r + 1), p T) ≤
      (∑ S ∈ subs n r, p S) * (∑ j ∈ Finset.univ \ head, l j) := by
    calc
      _ ≤ ∑ T ∈ subs n (r + 1), p T * ((T \ head).card : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro T ht; rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hp T)
        have q := Finset.le_card_sdiff head T
        rw [(Finset.mem_powersetCard.mp ht).2, hc] at q; exact_mod_cast q
      _ = _ := tail
      _ ≤ _ := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun S _ ↦
          mul_le_mul_of_nonneg_left (tailLe S) (hp S)
  change (∑ S ∈ subs n r, p S * _) ≤ (∑ S ∈ subs n r, p S) * _
  rw [count']
  have pos : (0 : ℝ) < (r + 1 - k : ℕ) := by exact_mod_cast (show 0 < r + 1 - k by omega)
  calc _ = ((r + 1 : ℝ) / (r + 1 - k : ℕ)) * ((r + 1 - k : ℕ) * (∑ T ∈ subs n (r + 1), p T)) := by
         field_simp
       _ ≤ _ := (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)

private abbrev first (n t : ℕ) := Finset.univ.filter (fun i : Fin n ↦ i.val < t)

private lemma first_card {t : ℕ} (ht : t ≤ n) : (first n t).card = t := by
  trans (Finset.univ : Finset (Fin t)).card
  · apply Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin t))
    · simp
    · intro a _ b _ h; exact Fin.ext (congrArg (fun i : Fin t ↦ i.val) h)
    · intro j _
      exact ⟨⟨j.val, j.isLt.trans_le ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  · simp

private lemma tail_eq (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (∑ j ∈ Finset.univ \ first n k, lam A j) = singularTailSq A k := by
  rw [singularTailSq_eq_sum_Ico]
  have mask : Finset.univ \ first n k = Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) := by
    ext; simp [first]
  have bounds : (Finset.range n).filter (fun j ↦ k ≤ j) = Finset.Ico k n := by
    ext; simp [and_comm]
  rw [mask, Finset.sum_filter, ← bounds, Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ if k ≤ j then A.toEuclideanLin.singularValues j ^ 2 else 0) n

end ColumnSelection

open ColumnSelection EckartYoungFrobenius in
/-- **An oversampled subset of actual columns achieves the Guruswami–Sinop Frobenius bound.**
For $k\le r\le\operatorname{rank}(A)$ one can select $r$ distinct columns $C$ of a real matrix
$A$ so that $\|A-CC^\dagger A\|_F^2$ is at most $(r + 1)/(r + 1 - k)$ times the sum of the squared
singular values after the largest $k$.

Source: V. Guruswami and A. K. Sinop, *Optimal Column-Based Low-Rank Matrix Reconstruction*,
Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms (2012),
1207–1214, doi:10.1137/1.9781611973099.95; read in arXiv:1104.1732v4
(https://arxiv.org/pdf/1104.1732v4), Theorem 4.1 and Lemma 3.1, p. 5, for positive $k\le r$.
The zero target rank case is derived here. -/
theorem exists_column_subset_frobSq_le {m n k r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hr : r ≤ A.rank) :
    ∃ S : Finset (Fin n), S.card = r ∧
      let C := A.submatrix id (fun j : S ↦ (j : Fin n))
      frobSq (A - C * C.moorePenrose * A) ≤
        ((r + 1 : ℝ) / ((r + 1 - k : ℕ) : ℝ)) * singularTailSq A k := by
  classical
  have rn := hr.trans A.rank_le_width
  let F := A.toEuclideanLin
  have rankF : Module.finrank ℝ F.range = A.rank :=
    (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  let D := fun S ↦ (corner (gram A) S).det
  let E := fun S ↦ frobSq (A - cols A S * (cols A S).moorePenrose * A)
  let p := fun S : Finset (Fin n) ↦ ∏ i ∈ S, lam A i
  let target := ((r + 1 : ℝ) / ((r + 1 - k : ℕ) : ℝ)) * singularTailSq A k
  have nonneg (S : Finset (Fin n)) : 0 ≤ D S := by
    change 0 ≤ ((cols A S)ᵀ * cols A S).det
    simpa only [conjTranspose_eq_transpose_of_trivial] using!
      (posSemidef_conjTranspose_mul_self (cols A S)).det_nonneg
  have mass : (∑ S ∈ subs n r, D S) = ∑ S ∈ subs n r, p S := by
    simpa only [zero_smul, add_zero, zero_mul, Finset.prod_const_one, mul_one] using weights A rn 0
  have pos : 0 < ∑ S ∈ subs n r, D S := by
    rw [mass]
    apply Finset.sum_pos' (fun S _ ↦ Finset.prod_nonneg fun i _ ↦ sq_nonneg _)
    refine ⟨first n r, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, first_card rn⟩, ?_⟩
    apply Finset.prod_pos; intro i hi
    apply sq_pos_of_pos; apply F.singularValues_pos_iff_lt_finrank_range.mpr
    rw [rankF]; exact ((Finset.mem_filter.mp hi).2 : i.val < r).trans_le hr
  have bound : (∑ S ∈ subs n r, D S * E S) ≤ (∑ S ∈ subs n r, D S) * target := by
    rw [residual_sum A rn, mass]
    simpa only [target, tail_eq] using spectral_bound (lam A) (fun i ↦ sq_nonneg _)
      hkr (first n k) (first_card (hkr.trans rn))
  obtain ⟨S, hs, hh⟩ : ∃ S ∈ subs n r, E S ≤ target := by
    by_contra! worse
    obtain ⟨S, hs, hp⟩ := Finset.exists_lt_of_sum_lt (s := subs n r) (f := fun _ ↦ 0) (g := D)
      (by simpa only [Finset.sum_const_zero] using pos)
    have lt := Finset.sum_lt_sum (fun S h ↦ mul_le_mul_of_nonneg_left (worse S h).le (nonneg S))
      ⟨S, hs, mul_lt_mul_of_pos_left (worse S hs) hp⟩
    rw [Finset.sum_mul] at bound; exact (not_lt_of_ge bound lt)
  exact ⟨S, (Finset.mem_powersetCard.mp hs).2, hh⟩

end Matrix
