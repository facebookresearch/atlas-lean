/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
import MathlibExt.Analysis.Fourier.DFTMatrix
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Matrix majorization of polynomial critical points -/

public noncomputable section
namespace Polynomial
namespace CriticalMajorization
open Matrix Finset ComplexConjugate

private abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private abbrev liftC {n : ℕ} (A : Sq n ℂ) := (C : ℂ →+* ℂ[X]).mapMatrix A

private lemma adj_similarity {n : ℕ} {G H : Sq n ℂ[X]} (gh : G * H = 1) (hg : H * G = 1)
    (M : Sq n ℂ[X]) : (G * M * H).adjugate = G * M.adjugate * H := by
  have inv_adj (A B : Sq n ℂ[X]) (ab : A * B = 1) : A.adjugate = A.det • B := by
    calc A.adjugate = A.adjugate * (A * B) := by rw [ab, Matrix.mul_one]
         _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have det : H.det * G.det = 1 := by rw [← det_mul, hg, det_one]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, inv_adj H G hg, inv_adj G H gh,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, det, one_smul, Matrix.mul_assoc]

private lemma cut_char {n : ℕ} (A : Sq (n + 1) ℂ) :
    (A.submatrix Fin.succ Fin.succ).charpoly = A.charmatrix.adjugate 0 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix]; simp only [Fin.val_zero, Nat.zero_add, pow_zero, one_mul]
  unfold Matrix.charpoly; congr 1; ext i j
  by_cases eq : i = j
  · subst j; simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply, eq]

private abbrev fourier (n : ℕ) : Sq n ℂ := (Matrix.dftUnitaryPos n).val

private lemma flat {n : ℕ} (j : Fin (n + 1)) :
    star (fourier (n + 1) j 0) * fourier (n + 1) j 0 = (((n + 1 : ℕ) : ℂ))⁻¹ := by
  have sq : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ ((n + 1 : ℕ) : ℝ) by positivity)
  change conj (dftMatrix (n + 1) 1 j 0) * dftMatrix (n + 1) 1 j 0 = _
  simp only [dftMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
    one_div, map_inv₀, Complex.conj_ofReal]; rw [← _root_.mul_inv_rev, ← pow_two, sq]

-- The characteristic polynomial of the compression is the (0,0) cofactor of the
-- Fourier-conjugated characteristic matrix. Flatness gives equal weights to all cofactors.
private lemma compression_char {n : ℕ} (z : Fin (n + 1) → ℂ) :
    let F := fourier (n + 1)
    let B := (star F * diagonal z * F).submatrix Fin.succ Fin.succ
    C (((n + 1 : ℕ) : ℂ)) * B.charpoly = derivative (∏ j, (X - C (z j))) := by
  classical
  let F := fourier (n + 1); let D := diagonal z; let A := star F * D * F
  let G := liftC (star F); let H := liftC F
  have sf : star F * F = 1 := UnitaryGroup.star_mul_self (dftUnitaryPos _)
  have fs : F * star F = 1 := mem_unitaryGroup_iff.mp (dftUnitaryPos _).property
  have gh : G * H = 1 := by dsimp only [G, H, liftC]; rw [← map_mul, sf, map_one]
  have hg : H * G = 1 := by dsimp only [G, H, liftC]; rw [← map_mul, fs, map_one]
  have comm : D * F = F * A := by
    dsimp only [A]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fs, Matrix.one_mul]
  have charm : A.charmatrix = G * D.charmatrix * H := by
    have e := charmatrix_mul_map_C_of_mul_eq_mul comm
    change D.charmatrix * H = H * A.charmatrix at e
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, gh, Matrix.one_mul]
  change C _ * (A.submatrix Fin.succ Fin.succ).charpoly = _
  rw [cut_char, charm, adj_similarity gh hg, charmatrix_diagonal, adjugate_diagonal,
    derivative_prod_finset, Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl; intro i _
  rw [Matrix.mul_diagonal]; simp only [derivative_X_sub_C, mul_one]
  let v := ∏ j ∈ univ.erase i, (X - C (z j))
  change C _ * ((C (star (F i 0)) * v) * C (F i 0)) = v
  calc _ = C (((n + 1 : ℕ) : ℂ) * (star (F i 0) * F i 0)) * v := by simp only [map_mul]; ring
       _ = v := by
         rw [flat, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), map_one, one_mul]

private lemma reorder {n : ℕ} (f g : Fin n → ℂ) (same : univ.val.map f = univ.val.map g) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, g (e i) = f i := by
  classical
  have count (h : Fin n → ℂ) (v : ℂ) : (univ.val.map h).count v = Fintype.card {i // h i = v} := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
      Fintype.card_subtype]
    change (univ.filter (fun i ↦ v = h i)).card = _; simp [eq_comm]
  have card (v : ℂ) : Fintype.card {i // f i = v} = Fintype.card {i // g i = v} := by
    rw [← count, same, count]
  let e (v : ℂ) := Fintype.equivOfCardEq (card v)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma weights {n : ℕ} (z : Fin (n + 1) → ℂ) :
    ∃ (t : Fin n → ℂ) (S : Matrix (Fin n) (Fin (n + 1)) ℝ),
      (derivative (∏ j, (X - C (z j)))).roots = univ.val.map t ∧
      (∀ i j, 0 ≤ S i j) ∧ (∀ i, ∑ j, S i j = 1) ∧
      (∀ j, ∑ i, S i j = (n : ℝ) / (n + 1)) ∧ ∀ i, t i = ∑ j, (S i j : ℂ) * z j := by
  classical
  let F := fourier (n + 1); let E := F.submatrix id Fin.succ
  let B := Eᴴ * diagonal z * E
  have cut : B = (star F * diagonal z * F).submatrix Fin.succ Fin.succ := by
    ext i j
    simp [B, E, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, Matrix.star_apply]
  obtain ⟨U, T, tri, schur⟩ := B.exists_unitaryGroup_isUpperTriangular
  let V : Sq n ℂ := U.val
  have vu : star V * V = 1 := UnitaryGroup.star_mul_self U
  have uv : V * star V = 1 := mem_unitaryGroup_iff.mp U.property
  have char : B.charpoly = T.charpoly := by
    rw [schur, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, vu, Matrix.one_mul]
  let W := E * V
  have colE : Eᴴ * E = 1 := by
    have e := UnitaryGroup.star_mul_self (dftUnitaryPos (n + 1))
    change star F * F = 1 at e
    ext i j; have entry := congrArg (fun M : Sq (n + 1) ℂ ↦ M i.succ j.succ) e
    simpa [Matrix.mul_apply, Matrix.star_apply, E, Matrix.one_apply] using entry
  have colW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, colE, Matrix.one_mul]
    exact vu
  have rowW : W * Wᴴ = E * Eᴴ := by
    dsimp only [W]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, show V * Vᴴ = 1 from uv,
      Matrix.one_mul]
  have diagW : Wᴴ * diagonal z * W = T := by
    dsimp only [W]; rw [conjTranspose_mul]; change star V * Eᴴ * diagonal z * (E * V) = _
    calc _ = star V * B * V := by simp only [B, Matrix.mul_assoc]
         _ = T := by
           rw [schur]; change star V * (V * T * star V) * V = T
           rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vu, Matrix.one_mul,
             Matrix.mul_assoc, vu, Matrix.mul_one]
  let S (i : Fin n) (j : Fin (n + 1)) := ‖W j i‖ ^ 2
  refine ⟨fun i ↦ T i i, S, ?_, fun i j ↦ sq_nonneg _, ?_, ?_, ?_⟩
  · rw [← compression_char z, ← cut, roots_C_mul _ (by exact_mod_cast Nat.succ_ne_zero n), char,
      T.charpoly_of_isUpperTriangular tri]
    convert! roots_multiset_prod_X_sub_C (univ.val.map fun i ↦ T i i) using 2
    rw [Multiset.map_map]; rfl
  · intro i; apply Complex.ofReal_injective
    have eq := congrArg (fun M : Sq n ℂ ↦ M i i) colW
    simpa [S, Matrix.mul_apply, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      using eq
  · intro j
    have full := congrArg (fun M : Sq (n + 1) ℂ ↦ M j j)
      (mem_unitaryGroup_iff.mp (dftUnitaryPos (n + 1)).property)
    change (F * star F) j j = _ at full
    have tail := congrArg (fun M : Sq (n + 1) ℂ ↦ M j j) rowW
    simp only [Matrix.mul_apply, conjTranspose_apply] at tail
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at full
    simp only [star_apply] at full
    rw [mul_comm (F j 0), flat] at full
    change _ + (∑ i, E j i * star (E j i)) = _ at full; rw [← tail] at full
    have eq : (((n + 1 : ℕ) : ℂ))⁻¹ + ((∑ i, S i j : ℝ) : ℂ) = 1 := by
      simpa [S, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_sum] using full
    apply Complex.ofReal_injective; push_cast
    have nz : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast at eq; field_simp [nz] at eq ⊢; linear_combination eq
  · intro i; change T i i = _; rw [← diagW, Matrix.mul_apply]; apply sum_congr rfl; intro j _
    rw [Matrix.mul_diagonal, conjTranspose_apply]; change conj (W j i) * z j * W j i = _
    rw [mul_right_comm, Complex.conj_mul']; simp [S]

end CriticalMajorization

open Finset in
/-- **Malamud's majorization of critical points by polynomial roots.** For a complex polynomial
of degree $n+1$, enumerate its roots as $z_j$ and its derivative's roots as $w_i$, both with
multiplicity. There is a nonnegative real matrix $S$ such that $w_i=\sum_j S_{ij}z_j$, each
row sums to one, and each column sums to $n/(n+1)$. The ordering of both lists is arbitrary.

Source: S. M. Malamud, *Inverse spectral problem for normal matrices and the Gauss–Lucas theorem*,
Transactions of the American Mathematical Society 357 (2005), no. 10, 4043–4064,
[DOI](https://doi.org/10.1090/S0002-9947-04-03649-9), read in
[arXiv:math/0304158v3](https://arxiv.org/pdf/math/0304158v3), §4.1, Theorem 4.3, p. 17,
case $k=1$, omitting the uniform row. In §4.2, (4.6) and Theorem 4.6, pp. 18–19, Malamud
credits the corresponding convex-function conjecture to de Bruijn and Springer [6] (not read).
The empty-row case in degree one is proved here. -/
theorem exists_criticalPoint_majorization {n : ℕ} (p : ℂ[X]) (hd : p.natDegree = n + 1)
    (z : Fin (n + 1) → ℂ) (w : Fin n → ℂ) (hz : univ.val.map z = p.roots)
    (hw : univ.val.map w = p.derivative.roots) :
    ∃ S : Matrix (Fin n) (Fin (n + 1)) ℝ, (∀ i j, 0 ≤ S i j) ∧ (∀ i, ∑ j, S i j = 1) ∧
      (∀ j, ∑ i, S i j = (n : ℝ) / (n + 1)) ∧ ∀ i, w i = ∑ j, (S i j : ℂ) * z j := by
  classical
  obtain ⟨t, S, ht, nonneg, row, col, bar⟩ := CriticalMajorization.weights z
  have fac := (IsAlgClosed.splits p).eq_prod_roots; rw [← hz, Multiset.map_map] at fac
  have lc : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega))
  have eq : p.derivative.roots = (derivative (∏ j, (X - C (z j)))).roots := by
    conv_lhs => rw [fac]
    rw [derivative_C_mul, roots_C_mul _ lc]; rfl
  obtain ⟨e, he⟩ := CriticalMajorization.reorder w t (hw.trans (eq.trans ht))
  refine ⟨fun i j ↦ S (e i) j, fun i j ↦ nonneg _ _, fun i ↦ row _, fun j ↦ ?_,
    fun i ↦ (he i).symm.trans (bar _)⟩
  exact (Equiv.sum_comp e (fun i ↦ S i j)).trans (col j)

end Polynomial
