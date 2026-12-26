/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import MathlibExt.Analysis.InnerProductSpace.EckartYoung
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.Compound
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import MathlibExt.Analysis.FunctionalAnalysis.SchurTest
import MathlibExt.LinearAlgebra.Matrix.FischerDeterminant
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A rectangular maximum-volume cross with full row rank

A row border controls the error through the determinant and cofactors of its row Gram matrix.
For an additional column the sum of the Gram determinants from deleting one column supplies
the oversampling factor. A column already included in the pivot is handled without duplicating
it: the rectangular cross need not reproduce every selected column.
-/

public section

open MathlibExt.Analysis.FunctionalAnalysis.SchurTest
open MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted

namespace Matrix
namespace RectCross

private abbrev gram {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) := A * Aᵀ
private abbrev pick {a b : ℕ} (f : Fin a ↪ Fin b) : Matrix (Fin a) (Fin b) ℝ :=
  (1 : Matrix (Fin b) (Fin b) ℝ).submatrix f id

private lemma gram_psd {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) : (gram A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

private lemma mixed {r q : ℕ} (B D : Matrix (Fin r) (Fin q) ℝ) :
    (B * Dᵀ).det ^ 2 ≤ (gram B).det * (gram D).det := by
  let e := fun s : Set.powersetCard (Fin q) r ↦ Set.powersetCard.ofFinEmbEquiv.symm s
  let v := fun (M : Matrix (Fin r) (Fin q) ℝ) s ↦ (M.submatrix id (e s)).det
  have cb : (B * Dᵀ).det = ∑ s, v B s * v D s := by
    rw [det_mul_eq_sum_minors]; apply Finset.sum_congr rfl; intro s _
    change _ * ((D.submatrix id (e s))ᵀ).det = _; rw [det_transpose]
  rw [cb, gram_det_eq_sum_minors, gram_det_eq_sum_minors]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

-- The sum of the q-column deletion volumes of V counts its r-minors q+1−r times.
private lemma deletion {r q : ℕ} (V : Matrix (Fin r) (Fin (q + 1)) ℝ) :
    ∑ j : Fin (q + 1), (gram (V.submatrix id j.succAbove)).det =
      ((q + 1 : ℝ) - r) * (gram V).det := by
  let H := gram V
  have rem (j : Fin (q + 1)) : gram (V.submatrix id j.succAbove) =
      H + vecMulVec (-(V.col j)) (V.col j) := by
    ext a b; change (∑ k : Fin q, V a (j.succAbove k) * V b (j.succAbove k)) =
      (∑ k, V a k * V b k) + (-(V a j)) * V b j
    rw [Fin.sum_univ_succAbove (fun k ↦ V a k * V b k) j]; ring
  have corr (j : Fin (q + 1)) : V.col j ⬝ᵥ H.adjugate *ᵥ (-V.col j) =
      -((Vᵀ * H.adjugate * V) j j) := by rw [mulVec_neg, dotProduct_neg, mul_mul_apply]; rfl
  simp_rw [rem, det_add_vecMulVec, corr, ← sub_eq_add_neg]; rw [Finset.sum_sub_distrib]
  change _ - (Vᵀ * H.adjugate * V).trace = _
  rw [trace_mul_cycle, mul_adjugate, trace_smul, trace_one, Fintype.card_fin]
  simp [H, smul_eq_mul]; ring

-- A Rayleigh lower bound involving the adjugate, valid without an inverse.
private lemma gram_rayleigh {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ)
    (z : EuclideanSpace ℝ (Fin a)) :
    (gram B).det * ‖z‖ ^ 2 ≤ (gram B).adjugate.trace * ‖Bᵀ.toEuclideanLin z‖ ^ 2 := by
  let G := gram B
  let V := G.adjugate * B
  let y := Bᵀ *ᵥ z.ofLp
  have sym : G.adjugateᵀ = G.adjugate := by rw [adjugate_transpose]; simp [G, gram, transpose_mul]
  have id : V * Bᵀ = G.det • (1 : Matrix (Fin a) (Fin a) ℝ) := by
    rw [show V = _ from rfl, Matrix.mul_assoc]; exact adjugate_mul G
  have vv : V * Vᵀ = G.det • G.adjugate := by
    change V * (G.adjugate * B)ᵀ = _
    rw [transpose_mul, sym, ← Matrix.mul_assoc, id, Matrix.smul_mul, Matrix.one_mul]
  have nn : 0 ≤ G.adjugate.trace := by
    by_cases hz : G.det = 0
    · apply Finset.sum_nonneg; intro i _
      cases a with
      | zero => exact Fin.elim0 i
      | succ k =>
        rw [diag_apply, adjugate_fin_succ_eq_det_submatrix]
        have sign : (-1 : ℝ) ^ (i.val + i.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
        rw [sign, one_mul]; exact ((gram_psd B).submatrix i.succAbove).det_nonneg
    · have eq := congrArg trace vv
      rw [trace_smul, smul_eq_mul] at eq
      exact nonneg_of_mul_nonneg_right (eq ▸ (gram_psd V).trace_nonneg)
        (lt_of_le_of_ne (gram_psd B).det_nonneg (Ne.symm hz))
  by_cases hz : G.det = 0
  · change G.det * _ ≤ G.adjugate.trace * _; rw [hz, zero_mul]; positivity
  have detpos : 0 < G.det := lt_of_le_of_ne (gram_psd B).det_nonneg (Ne.symm hz)
  have coord (i : Fin a) : (G.det * z i) ^ 2 ≤ (G.det * G.adjugate i i) * (∑ j, (y j) ^ 2) := by
    have vact : V *ᵥ y = G.det • z.ofLp := by
      change V *ᵥ (Bᵀ *ᵥ z.ofLp) = _; rw [mulVec_mulVec, id, smul_mulVec, one_mulVec]
    have vnorm : (∑ j, (V i j) ^ 2) = G.det * G.adjugate i i := by
      simpa only [Matrix.mul_apply, transpose_apply, ← pow_two] using!
        congrArg (fun M : Matrix (Fin a) (Fin a) ℝ ↦ M i i) vv
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (V i) y
    rw [vnorm] at cauchy; exact (congrArg (fun w : Fin a → ℝ ↦ w i ^ 2) vact).symm.le.trans cauchy
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ coord i
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at sum
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change G.det * (∑ i, (z i) ^ 2) ≤ (∑ i, G.adjugate i i) * ∑ j, (y j) ^ 2
  apply le_of_mul_le_mul_left _ detpos
  simpa only [sq, mul_assoc] using sum

private lemma pick_right {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (g : Fin c ↪ Fin b) :
    X * (pick g)ᵀ = X.submatrix id g := by
  ext i j; simp [pick, Matrix.mul_apply, Matrix.one_apply, mul_ite]

private lemma pick_orth {a b : ℕ} (g : Fin a ↪ Fin b) : pick g * (pick g)ᵀ = 1 := by
  ext i j; simp [pick, Matrix.mul_apply, Matrix.one_apply, mul_ite, g.injective.eq_iff]

private lemma contract {a b : ℕ} (g : Fin a ↪ Fin b) :
    (∀ x, ‖(pick g).toEuclideanLin x‖ ≤ ‖x‖) ∧ (∀ z, ‖(pick g)ᵀ.toEuclideanLin z‖ ≤ ‖z‖) := by
  have row (i) : ∑ j, ‖pick g i j‖ ≤ 1 := by simp [pick, Matrix.one_apply, apply_ite]
  have col (j) : ∑ i, ‖pick g i j‖ ≤ 1 := by
    by_cases h : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := h; simp [pick, Matrix.one_apply, apply_ite, g.injective.eq_iff]
    · have n (i) : g i ≠ j := fun e ↦ h ⟨i, e⟩
      simp [pick, n]
  constructor <;> intro x
  · simpa only [one_mul, Real.sqrt_one] using
      schur_apply_le (pick g) zero_le_one zero_le_one row col x
  · simpa only [one_mul, Real.sqrt_one] using
      schur_apply_le (pick g)ᵀ zero_le_one zero_le_one col row x

-- The row-bordered Gram determinant times the inverse cofactor scale is controlled by
-- the next singular value of the full matrix, rather than by an entrywise perturbation norm.
private lemma compare_sigma {m n r t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (r + 1) ↪ Fin m) (g : Fin t ↪ Fin n) (w c u : ℝ) (hw : 0 < w) (hc : 0 < c)
    (lower : u ^ 2 * w ≤ (gram (A.submatrix f g)).det)
    (upper : (gram (A.submatrix f g)).adjugate.trace ≤ c * w) :
    |u| ≤ Real.sqrt c * A.toEuclideanLin.singularValues r := by
  let B := A.submatrix f g
  let T := A.toEuclideanLin
  let P := (pick g).toEuclideanLin
  let Q := (pick f)ᵀ.toEuclideanLin
  have rep : Bᵀ.toEuclideanLin = P ∘ₗ T.adjoint ∘ₗ Q := by
    have ab : Bᵀ = pick g * Aᵀ * (pick f)ᵀ := by
      ext i j; simp [B, pick, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite]
    rw [ab]; change ((pick g * Aᵀ * (pick f)ᵀ).toLpLin 2 2) = _
    rw [toLpLin_mul 2 2 2, toLpLin_mul 2 2 2, LinearMap.comp_assoc]
    have tr : Aᵀ.toEuclideanLin = T.adjoint := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        toEuclideanLin_conjTranspose_eq_adjoint A
    rw [← tr]
  have pos := Real.sqrt_pos.mpr hc
  rw [mul_comm (Real.sqrt c)]; apply (div_le_iff₀ pos).mp
  change _ ≤ T.singularValues r; rw [← eckartYoung_best_rank_approx_operator_norm T r]
  apply le_csInf
  · refine ⟨_, 0, ?_, rfl⟩; rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  · rintro _ ⟨L, rankL, rfl⟩
    let F := L.adjoint ∘ₗ Q
    have dim : Module.finrank ℝ F.range ≤ r :=
      (Submodule.finrank_mono (LinearMap.range_comp_le_range Q L.adjoint)).trans
        (L.finrank_range_adjoint.le.trans rankL)
    obtain ⟨z, hz, kill⟩ : ∃ z ≠ 0, F z = 0 := by
      by_contra! hn
      have zero := LinearMap.ker_eq_bot'.mpr (fun z e ↦ by_contra fun nz ↦ hn z nz e)
      have add := F.finrank_range_add_finrank_ker
      rw [zero, finrank_bot, add_zero, finrank_euclideanSpace_fin] at add; omega
    have action : Bᵀ.toEuclideanLin z = P ((T - L).adjoint (Q z)) := by
      change L.adjoint (Q z) = 0 at kill; rw [rep, map_sub]; simp [kill]
    have normAdj : ‖(T - L).adjoint.toContinuousLinearMap‖ = ‖(T - L).toContinuousLinearMap‖ := by
      rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]
    let N := ‖(T - L).toContinuousLinearMap‖
    have res : ‖Bᵀ.toEuclideanLin z‖ ≤ N * ‖z‖ := by
      rw [action]; have e := (T - L).adjoint.toContinuousLinearMap.le_opNorm (Q z)
      rw [normAdj] at e
      exact ((contract g).1 _).trans (e.trans
        (mul_le_mul_of_nonneg_left ((contract f).2 z) (norm_nonneg _)))
    have ray := gram_rayleigh B z
    have sqbound : u ^ 2 * w * ‖z‖ ^ 2 ≤ c * w * (N * ‖z‖) ^ 2 := calc
      _ ≤ (gram B).det * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right lower (sq_nonneg _)
      _ ≤ _ := ray
      _ ≤ c * w * ‖Bᵀ.toEuclideanLin z‖ ^ 2 := mul_le_mul_of_nonneg_right upper (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) res 2) (mul_pos hc hw).le
    rw [mul_pow] at sqbound
    have cancel : u ^ 2 * w ≤ c * w * N ^ 2 := le_of_mul_le_mul_right
      (by simpa only [← mul_assoc] using sqbound) (sq_pos_of_pos (norm_pos_iff.mpr hz))
    have small : u ^ 2 ≤ c * N ^ 2 := le_of_mul_le_mul_right (by nlinarith only [cancel]) hw
    apply (div_le_iff₀ pos).mpr; change |u| ≤ N * Real.sqrt c
    have bnd : |u| ^ 2 ≤ (N * Real.sqrt c) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hc.le]; simpa only [mul_comm c] using small
    exact le_of_sq_le_sq bnd (mul_nonneg (norm_nonneg _) pos.le)

private lemma pinv_eq {r q : ℕ} (U : Matrix (Fin r) (Fin q) ℝ) (w : (gram U).det ≠ 0) :
    U.moorePenrose = Uᵀ * (gram U)⁻¹ := by
  let G := gram U
  let V := Uᵀ * G⁻¹
  have sym : Gᵀ = G := by simp [G, gram, transpose_mul]
  have uv : U * V = 1 := by
    change U * (Uᵀ * G⁻¹) = _; rw [← Matrix.mul_assoc]
    exact mul_nonsing_inv G (isUnit_iff_ne_zero.mpr w)
  have p : IsMoorePenroseInverse U V := by
    refine ⟨by rw [uv, Matrix.one_mul], by rw [Matrix.mul_assoc, uv, Matrix.mul_one], ?_, ?_⟩
    · rw [uv, transpose_one]
    · change (Uᵀ * G⁻¹ * U)ᵀ = _; rw [transpose_mul, transpose_mul, transpose_transpose,
        transpose_nonsing_inv, sym, Matrix.mul_assoc]
  exact p.eq_moorePenrose.symm

-- Pair the row border with the original rows extended by zero, followed by the target
-- coordinate. The mixed determinant is the Gram weight times the scalar cross error.
private lemma lower_border {r q t : ℕ} (B : Matrix (Fin (r + 1)) (Fin t) ℝ) (g : Fin q ↪ Fin t)
    (j : Fin t) (nz : (gram (B.submatrix Fin.castSucc g)).det ≠ 0) :
    let U := B.submatrix Fin.castSucc g
    let C := B.submatrix id g
    let R := B.submatrix Fin.castSucc id
    ((B - C * U.moorePenrose * R) (Fin.last r) j) ^ 2 * (gram U).det ≤ (gram B).det := by
  intro U C R
  let G := gram U
  let w := B.submatrix (fun _ : Fin 1 ↦ Fin.last r) id
  let f : Fin 1 ↪ Fin t := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let K := U * pick g
  let J := pick f
  let D := fromRows K J
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  let H := D.submatrix e.symm id
  have be : B.submatrix e id = fromRows R w := by
    ext a b; cases a with
    | inl a => rfl
    | inr a => fin_cases a; rfl
  have de : H.submatrix e id = D := by ext a b; simp [H, submatrix_apply]
  have product (F : Matrix (Fin (r + 1)) (Fin t) ℝ) :
      (F * Hᵀ).submatrix e e = F.submatrix e id * Dᵀ := by rw [← de]; rfl
  have rk : R * Kᵀ = G := by
    change R * (U * pick g)ᵀ = _; rw [transpose_mul, ← Matrix.mul_assoc, pick_right]; rfl
  have kk : K * Kᵀ = G := by
    change (U * pick g) * (U * pick g)ᵀ = _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pick g), pick_orth, Matrix.one_mul]
  have jj : J * Jᵀ = 1 := pick_orth f
  let _ := G.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr nz)
  have err : (B * Hᵀ).det = G.det * (B - C * U.moorePenrose * R) (Fin.last r) j := by
    rw [← det_submatrix_equiv_self e, product, be]
    change ((fromRows R w) * (fromRows K J)ᵀ).det = _
    rw [transpose_fromRows, fromRows_mul_fromCols, rk, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
      det_fin_one, pinv_eq U nz]
    have wk : w * Kᵀ = w.submatrix id g * Uᵀ := by
      dsimp only [K]; rw [transpose_mul, ← Matrix.mul_assoc, pick_right]
    rw [wk, show J = _ from rfl, pick_right, pick_right]; simp only [Matrix.mul_assoc]; rfl
  have small : (gram H).det ≤ G.det := by
    rw [← det_submatrix_equiv_self e, show (gram H).submatrix e e = D * Dᵀ by rw [← de]; rfl]
    have bb : D * Dᵀ = fromBlocks G (K * Jᵀ) (K * Jᵀ)ᴴ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [D, transpose_fromRows, fromRows_mul_fromCols, kk, jj,
        conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    have psd := posSemidef_self_mul_conjTranspose D
    rw [conjTranspose_eq_transpose_of_trivial, bb] at psd
    simpa only [← bb, det_one, mul_one] using fischer_det_fromBlocks_le psd
  have sq := (mixed B H).trans (mul_le_mul_of_nonneg_left small (gram_psd B).det_nonneg)
  rw [err, mul_pow] at sq
  have pos : 0 < G.det := lt_of_le_of_ne (gram_psd U).det_nonneg (Ne.symm nz)
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [sq]

private lemma trace_bound {m n r t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (r + 1) ↪ Fin m) (g : Fin t ↪ Fin n) {c : ℝ}
    (row_bound : ∀ e : Fin r ↪ Fin m, (gram (A.submatrix e g)).det ≤ c) :
    (gram (A.submatrix f g)).adjugate.trace ≤ (r + 1 : ℝ) * c := by
  calc
    _ ≤ ∑ _i : Fin (r + 1), c := by
      apply Finset.sum_le_sum; intro i _
      rw [diag_apply, adjugate_fin_succ_eq_det_submatrix,
        show (-1 : ℝ) ^ (i.val + i.val) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
      exact row_bound (i.succAboveOrderEmb.toEmbedding.trans f)
    _ = _ := by simp

end RectCross

open RectCross in
/-- **Entrywise error bound for a rectangular maximum-volume cross with full row rank.**
Choose $r$ rows and $q\ge r$ columns of a real matrix $A$, giving a full-row-rank pivot $U$.
Suppose its $r$-volume $\sqrt{\det(UU^T)}$ is maximal among all $r\times q$ selections.
For the selected columns $C$ and rows $R$, each entry of $A-CU^\dagger R$ has absolute value
at most $\sqrt{(r + 1)(1+r/(q - r + 1))}\,\sigma_{r+1}(A)$, with singular values numbered from one.

Source: F. de Hoog and M. Hegland, *A note on error bounds for pseudo skeleton approximations
of matrices*, Linear Algebra and its Applications 669 (2023), 102–117,
doi:10.1016/j.laa.2023.03.024; read in arXiv:2107.01819v2 (https://arxiv.org/pdf/2107.01819v2),
Theorem 2, (1), p. 3, attributing the result to A. I. Osinsky and N. L. Zamarashkin.
Their $r$-projective volume is the product of the leading $r$ singular values. We take $p=r$,
so truncation does not change $U$, and its volume is the square root of its row Gram
determinant. The empty-row case is derived here. -/
theorem abs_cross_error_le_of_maximal_row_volume {m n r q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ri : Fin r ↪ Fin m) (ci : Fin q ↪ Fin n) (rq : r ≤ q) (full : (A.submatrix ri ci).rank = r)
    (maximal : ∀ (s : Fin r ↪ Fin m) (t : Fin q ↪ Fin n),
      Real.sqrt ((A.submatrix s t) * (A.submatrix s t)ᵀ).det ≤
        Real.sqrt ((A.submatrix ri ci) * (A.submatrix ri ci)ᵀ).det) (i : Fin m) (j : Fin n) :
    |(A - A.submatrix id ci * (A.submatrix ri ci).moorePenrose * A.submatrix ri id) i j| ≤
      Real.sqrt ((r + 1 : ℝ) * (1 + r / ((q - r + 1 : ℕ) : ℝ))) *
        A.toEuclideanLin.singularValues r := by
  let U := A.submatrix ri ci
  let W := (gram U).det
  let a := (1 + r / ((q - r + 1 : ℕ) : ℝ))
  let err := (A - A.submatrix id ci * U.moorePenrose * A.submatrix ri id) i j
  have unit : IsUnit (gram U) := by
    apply mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (gram U).mulVecLin; apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, show gram U = U * Uᵀ from rfl, rank_self_mul_transpose, full,
      Module.finrank_pi, Fintype.card_fin]
  have nz := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit)
  have pos : 0 < W := lt_of_le_of_ne (gram_psd U).det_nonneg (Ne.symm nz)
  have mx (f : Fin r ↪ Fin m) (g : Fin q ↪ Fin n) : (gram (A.submatrix f g)).det ≤ W :=
    (Real.sqrt_le_sqrt_iff (gram_psd U).det_nonneg).mp (maximal f g)
  have hfac : 0 < (r + 1 : ℝ) * a := by dsimp only [a]; positivity
  change |err| ≤ Real.sqrt ((r + 1 : ℝ)*a) * A.toEuclideanLin.singularValues r
  by_cases hi : i ∈ Set.range ri
  · obtain ⟨k, rfl⟩ := hi
    have uv : U * U.moorePenrose = 1 := by
      rw [pinv_eq U nz, ← Matrix.mul_assoc]
      exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit)
    change |A (ri k) j - ((U * U.moorePenrose) * A.submatrix ri id) k j| ≤ _
    rw [uv, Matrix.one_mul]; change |A (ri k) j - A (ri k) j| ≤ _; rw [sub_self, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (A.toEuclideanLin.singularValues_nonneg _)
  let f := Fin.Embedding.snoc ri hi
  have fr (b) : f b.castSucc = ri b := Fin.Embedding.snoc_castSucc ..
  have fl : f (Fin.last r) = i := Fin.Embedding.snoc_last ..
  by_cases hj : j ∈ Set.range ci
  · obtain ⟨b, rfl⟩ := hj
    let B := A.submatrix f ci
    have pivot : B.submatrix Fin.castSucc (Function.Embedding.refl (Fin q)) = U := by
      ext a c; change A (f a.castSucc) (ci c) = _; rw [fr]; rfl
    have low := lower_border B (Function.Embedding.refl (Fin q)) b (by rwa [pivot])
    dsimp only at low
    rw [pivot] at low
    have same : (B - B.submatrix id (Function.Embedding.refl (Fin q)) * U.moorePenrose *
        B.submatrix Fin.castSucc id) (Fin.last r) b = err := by
      change A (f (Fin.last r)) (ci b) - _ = _
      simp only [B, err, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq, fl, fr,
        Function.Embedding.refl_apply]
    rw [same] at low
    apply compare_sigma A f ci W _ err pos hfac low
    refine (trace_bound A f ci (fun u ↦ mx u ci)).trans ?_
    have one : 1 ≤ a := le_add_of_nonneg_right (by positivity)
    calc (r + 1 : ℝ) * W ≤ (r + 1 : ℝ) * (a * W) := by
           gcongr; exact le_mul_of_one_le_left pos.le one
         _ = _ := (mul_assoc ..).symm
  · let g := Fin.Embedding.snoc ci hj
    let B := A.submatrix f g
    let e : Fin q ↪ Fin (q + 1) := Fin.castSuccEmb
    have gc (b) : g (e b) = ci b := Fin.Embedding.snoc_castSucc ..
    have gl : g (Fin.last q) = j := Fin.Embedding.snoc_last ..
    have pivot : B.submatrix Fin.castSucc e = U := by
      ext a b; change A (f a.castSucc) (g (e b)) = _; rw [fr, gc]; rfl
    have low := lower_border B e (Fin.last q) (by rwa [pivot])
    dsimp only at low
    rw [pivot] at low
    have same : (B - B.submatrix id e * U.moorePenrose * B.submatrix Fin.castSucc id)
        (Fin.last r) (Fin.last q) = err := by
      change A (f (Fin.last r)) (g (Fin.last q)) - _ = _
      simp only [B, err, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq, fl, fr, gl, gc]
    rw [same] at low
    apply compare_sigma A f g W _ err pos hfac low
    rw [mul_assoc]; apply trace_bound; intro h
    let V := A.submatrix h g
    have calcSum := deletion V
    have sumBound : ((q + 1 : ℝ) - r) * (gram V).det ≤ (q + 1 : ℝ) * W := by
      rw [← calcSum]; calc
        _ ≤ ∑ _j : Fin (q + 1), W :=
          Finset.sum_le_sum fun v _ ↦ mx h (v.succAboveOrderEmb.toEmbedding.trans g)
        _ = _ := by simp
    have cast : ((q - r + 1 : ℕ) : ℝ) = (q + 1 : ℝ) - r := by
      rw [Nat.cast_add, Nat.cast_sub rq, Nat.cast_one]; ring
    have den : (0 : ℝ) < ((q - r + 1 : ℕ) : ℝ) := by positivity
    have ratio : a = (q + 1 : ℝ) / ((q - r + 1 : ℕ) : ℝ) := by
      apply (eq_div_iff den.ne').mpr; change (1 + _ / _) * _ = _
      rw [add_mul, one_mul, div_mul_cancel₀ _ den.ne', cast]; ring
    rw [ratio, div_mul_eq_mul_div]; apply (le_div_iff₀ den).mpr; rwa [cast, mul_comm]

end Matrix
