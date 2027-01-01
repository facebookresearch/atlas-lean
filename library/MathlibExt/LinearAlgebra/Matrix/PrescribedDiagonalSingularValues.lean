/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.LinearAlgebra.Matrix.RealSchurHorn
import MathlibExt.LinearAlgebra.Matrix.GivensFactorization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

/-!
# Prescribed singular values and diagonal entries

The last signed inequality contains information that is not supplied by weak majorization.
Necessity splits off the smallest singular value times a unitary. For sufficiency, a rotation in
one coordinate plane produces a real matrix whose symmetric part has trace and eigenvalue sums
suitable for the real Schur–Horn theorem. Phases and a permutation restore the prescribed diagonal.
-/

namespace Matrix
namespace SingularDiagonal

open Finset
open scoped ComplexConjugate ComplexOrder

private abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev RMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev orbit {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ) :=
  U.val * diagonal (fun i ↦ (s i : ℂ)) * V.valᴴ

private lemma weighted {ι : Type*} [Fintype ι] (T : Finset ι) (s w : ι → ℝ) (c : ℝ)
    (hi : ∀ i ∈ T, c ≤ s i) (ho : ∀ i ∉ T, s i ≤ c) (lo : ∀ i, 0 ≤ w i)
    (up : ∀ i, w i ≤ 1) (mass : ∑ i, w i = T.card) :
    ∑ i, w i * s i ≤ ∑ i ∈ T, s i := by
  classical
  let a (i : ι) : ℝ := if i ∈ T then 1 else 0
  have h : ∑ i, (w i - a i) * (s i - c) ≤ 0 := sum_nonpos fun i _ ↦ by
    by_cases h : i ∈ T
    · exact mul_nonpos_of_nonpos_of_nonneg (by simpa [a, h] using up i) (sub_nonneg.mpr (hi i h))
    · exact mul_nonpos_of_nonneg_of_nonpos (by simpa [a, h] using lo i) (sub_nonpos.mpr (ho i h))
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul] at h
  simpa [a, ite_mul, ← sum_filter, mass] using h

private lemma bistochastic {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    (∀ i, ∑ j, ‖U.val i j‖ ^ 2 = 1) ∧ (∀ j, ∑ i, ‖U.val i j‖ ^ 2 = 1) := by
  have left := mem_unitaryGroup_iff.mp U.prop
  have right := mem_unitaryGroup_iff'.mp U.prop
  constructor
  · intro i; apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_sum, Complex.ofReal_one, Matrix.mul_apply, star_eq_conjTranspose,
      conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Matrix.one_apply_eq] using congrFun (congrFun left i) i
  · intro j; apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_sum, Complex.ofReal_one, Matrix.mul_apply, star_eq_conjTranspose,
      conjTranspose_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] using congrFun (congrFun right j) j

private lemma partial_bound {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (T : Finset (Fin n)) (c : ℝ)
    (hi : ∀ i ∈ T, c ≤ s i) (ho : ∀ i ∉ T, s i ≤ c) :
    ∑ i ∈ T, ‖orbit U V s i i‖ ≤ ∑ i ∈ T, s i := by
  let a (i j : Fin n) := (‖U.val i j‖ ^ 2 + ‖V.val i j‖ ^ 2) / 2
  have row (i) : ∑ j, a i j = 1 := by
    simp only [a, ← sum_div, sum_add_distrib, (bistochastic U).1, (bistochastic V).1]; norm_num
  have col (j) : ∑ i, a i j = 1 := by
    simp only [a, ← sum_div, sum_add_distrib, (bistochastic U).2, (bistochastic V).2]; norm_num
  have entry (i) : ‖orbit U V s i i‖ ≤ ∑ j, a i j * s j := by
    rw [orbit, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [mul_diagonal, conjTranspose_apply, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (hs j)]
    calc _ = (‖U.val i j‖ * ‖V.val i j‖) * s j := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by
           dsimp [a]; nlinarith [sq_nonneg (‖U.val i j‖ - ‖V.val i j‖)]) (hs j)
  calc _ ≤ ∑ i ∈ T, ∑ j, a i j * s j := sum_le_sum fun i _ ↦ entry i
       _ = ∑ j, (∑ i ∈ T, a i j) * s j := by rw [sum_comm]; simp_rw [sum_mul]
       _ ≤ _ := weighted T s _ c hi ho (fun j ↦ sum_nonneg fun i _ ↦ by dsimp [a]; positivity)
         (fun j ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ by
           dsimp [a]; positivity)).trans_eq (col j)) (by rw [sum_comm]; simp [row])

private lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  · exact ⟨(‖z‖ : ℂ) / z, by simp [norm_ne_zero_iff.mpr h], div_mul_cancel₀ _ h⟩

private lemma phase_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ)
    (h : ∀ i, ‖u i‖ = 1) : diagonal u ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]; congr 1; ext i
  simp [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]

private lemma norm_apply {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (i j : Fin n) : ‖U.val i j‖ ≤ 1 := by
  have h := (single_le_sum (f := fun k ↦ ‖U.val i k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
    (mem_univ j)).trans_eq ((bistochastic U).1 i)
  nlinarith [sq_nonneg (‖U.val i j‖ - 1)]

private lemma unitary_vector {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    ∑ i, ‖(U.val *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have form (x : Fin n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.ofReal_sum, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_inj.mp
  rw [← form, ← form, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show U.valᴴ * U.val = 1 from mem_unitaryGroup_iff'.mp U.prop, vecMul_one]

private lemma trace_neg {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ)
    (hv : v ≠ 0) (eig : U.val *ᵥ v = -v) : U.val.trace.re ≤ n - 1 := by
  classical
  let z := WithLp.toLp 2 v
  have hz : z ≠ 0 := by simpa [z] using hv
  let y := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, norm_ne_zero_iff.mpr hz]
  let L := Fin.last n
  have orth : Orthonormal ℂ (({L} : Set (Fin (n + 1))).domRestrict (fun _ ↦ y)) :=
    orthonormal_subsingleton_iff.mpr (fun _ ↦ hy)
  obtain ⟨b, hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let std := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let Q : unitaryGroup (Fin (n + 1)) ℂ := ⟨std.toBasis.toMatrix b.toBasis,
    std.toMatrix_orthonormalBasis_mem_unitary b⟩
  let T := star Q * U * Q
  have eq : T.val.trace = U.val.trace := by
    change ((Q.valᴴ * U.val) * Q.val).trace = _
    rw [trace_mul_comm, ← Matrix.mul_assoc,
      show Q.val * Q.valᴴ = 1 from mem_unitaryGroup_iff.mp Q.prop, Matrix.one_mul]
  have qcol : Q.val *ᵥ Pi.single L 1 = ((‖z‖⁻¹ : ℝ) : ℂ) • v := by
    rw [mulVec_single_one]; change (b L).ofLp = _; rw [hb L (Set.mem_singleton L)]; rfl
  have e : T.val *ᵥ Pi.single L 1 = -Pi.single L 1 := by
    change (Q.valᴴ * U.val * Q.val) *ᵥ _ = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, qcol, mulVec_smul, eig, smul_neg, ← qcol, mulVec_neg,
      mulVec_mulVec, show Q.valᴴ * Q.val = 1 from mem_unitaryGroup_iff'.mp Q.prop, one_mulVec]
  have last : T.val L L = -1 := by simpa [mulVec_single_one] using congrFun e L
  rw [← eq, trace, Fin.sum_univ_castSucc, diag_apply, last, Complex.add_re, Complex.re_sum]
  have h : ∑ i : Fin n, (T.val i.castSucc i.castSucc).re ≤ ∑ _ : Fin n, (1 : ℝ) :=
    sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans (norm_apply T _ _)
  simpa [diag_apply] using add_le_add_right h (-1)

-- Fix the phases of the first n diagonal entries. The first n rows of I + Q have a common
-- null vector; its last coordinate determines a final row phase which gives eigenvalue -1.
private lemma unitary_signed {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) :
    ∑ i : Fin n, ‖U.val i.castSucc i.castSucc‖ - ‖U.val (Fin.last n) (Fin.last n)‖ ≤ n - 1 := by
  classical
  choose a ha ae using fun i : Fin (n + 1) ↦ phase (U.val i i)
  let Q : unitaryGroup (Fin (n + 1)) ℂ := ⟨diagonal a, phase_diagonal a ha⟩ * U
  let X := ((1 : CMat (n + 1)) + Q.val).submatrix Fin.castSucc id
  obtain ⟨v, hv, ker⟩ : ∃ v ≠ 0, X *ᵥ v = 0 := by
    have rank := X.mulVecLin.finrank_range_add_finrank_ker
    change X.rank + _ = _ at rank
    have le := X.rank_le_card_height
    simp only [Module.finrank_pi, Fintype.card_fin] at rank le
    have pos : 0 < Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by omega
    obtain ⟨v, hv, hn⟩ := (LinearMap.ker X.mulVecLin).ne_bot_iff.mp
      (Submodule.one_le_finrank_iff.mp pos)
    exact ⟨v, hn, hv⟩
  have head (i : Fin n) : (Q.val *ᵥ v) i.castSucc = -v i.castSucc := by
    have h := congrFun ker i
    change (((1 : CMat (n + 1)) + Q.val) *ᵥ v) i.castSucc = 0 at h
    rw [add_mulVec, one_mulVec, Pi.add_apply] at h; linear_combination h
  let L := Fin.last n
  have last : ‖(Q.val *ᵥ v) L‖ = ‖v L‖ := by
    have h := unitary_vector Q v; rw [Fin.sum_univ_castSucc] at h
    conv_rhs at h => rw [Fin.sum_univ_castSucc]
    simp only [head, norm_neg, add_right_inj] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  obtain ⟨u, hu, he⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (Q.val *ᵥ v) L = -v L := by
    by_cases h : (Q.val *ᵥ v) L = 0
    · have h' : v L = 0 := norm_eq_zero.mp (by rw [← last, h, norm_zero])
      exact ⟨1, by simp, by simp [h, h']⟩
    · exact ⟨-v L / (Q.val *ᵥ v) L, by simp [norm_neg, ← last, norm_ne_zero_iff.mpr h],
        div_mul_cancel₀ _ h⟩
  let d : Fin (n + 1) → ℂ := Fin.snoc (fun _ ↦ 1) u
  have hd (i) : ‖d i‖ = 1 := by induction i using Fin.lastCases <;> simp [d, hu]
  let W : unitaryGroup (Fin (n + 1)) ℂ := ⟨diagonal d, phase_diagonal d hd⟩ * Q
  have eig : W.val *ᵥ v = -v := by
    change (diagonal d * Q.val) *ᵥ _ = _; rw [← mulVec_mulVec]; funext i
    rw [mulVec_diagonal, Pi.neg_apply]
    induction i using Fin.lastCases
    · simpa only [d, Fin.snoc_last] using he
    · rename_i i; simpa only [d, Fin.snoc_castSucc, one_mul] using head i
  have h := trace_neg W v hv eig
  have wh (i : Fin n) : W.val i.castSucc i.castSucc = ‖U.val i.castSucc i.castSucc‖ := by
    change (diagonal d * (diagonal a * U.val)) _ _ = _
    simp [diagonal_mul, d, ae]
  have wl : ‖W.val L L‖ = ‖U.val L L‖ := by
    change ‖(diagonal d * (diagonal a * U.val)) L L‖ = _
    simp [diagonal_mul, hd, ha]
  rw [trace, Fin.sum_univ_castSucc, Complex.add_re, Complex.re_sum] at h
  simp only [diag_apply, wh, Complex.ofReal_re] at h
  have lb := (abs_le.mp (Complex.abs_re_le_norm (W.val L L))).1
  rw [wl] at lb
  change _ + (W.val L L).re ≤ _ at h
  linarith

private lemma necessity {n : ℕ} (U V : unitaryGroup (Fin (n + 1)) ℂ) (s : Fin (n + 1) → ℝ)
    (hs : Antitone s) (hn : ∀ i, 0 ≤ s i) :
    let x i := ‖orbit U V s i i‖
    (∀ p, ∑ i ∈ Iic p, x i ≤ ∑ i ∈ Iic p, s i) ∧
      ∑ i, x i - 2 * x (Fin.last n) ≤ ∑ i, s i - 2 * s (Fin.last n) := by
  intro x
  refine ⟨fun p ↦ partial_bound U V s hn _ (s p) (fun i hi ↦ hs (mem_Iic.mp hi))
    (fun i hi ↦ hs (le_of_not_ge (fun h ↦ hi (mem_Iic.mpr h)))), ?_⟩
  let L := Fin.last n
  let c := s L
  have hc : 0 ≤ c := hn L
  let r i := s i - c
  let R := orbit U V r
  let W := U * star V
  have split : orbit U V s = R + (c : ℂ) • W.val := by
    have ds : diagonal (fun i ↦ (s i : ℂ)) = diagonal (fun i ↦ (r i : ℂ)) + (c : ℂ) • 1 := by
      ext i j; by_cases h : i = j
      · subst j; simp [r]
      · simp [h]
    simp only [orbit, ds, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, R, W]; rfl
  have total := partial_bound U V r (fun i ↦ sub_nonneg.mpr (hs (Fin.le_last i))) univ 0
    (fun i _ ↦ sub_nonneg.mpr (hs (Fin.le_last i))) (by simp)
  have val (i) : orbit U V s i i = R i i + (c : ℂ) * W.val i i := by rw [split]; rfl
  have up (i) : x i ≤ ‖R i i‖ + c * ‖W.val i i‖ := by
    simpa only [x, val, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc] using
      norm_add_le (R i i) ((c : ℂ) * W.val i i)
  have low : c * ‖W.val L L‖ ≤ x L + ‖R L L‖ := by
    rw [show c * ‖W.val L L‖ = ‖(c : ℂ) * W.val L L‖ by simp [abs_of_nonneg hc]]
    change _ ≤ ‖orbit U V s L L‖ + _; rw [← norm_neg (R L L)]
    exact (by simpa only [val, add_neg_cancel_left, add_comm (R L L), add_neg_cancel_right] using
      norm_add_le (orbit U V s L L) (-R L L))
  have h := unitary_signed W
  have sum := sum_le_sum (s := univ) (fun i _ ↦ up (Fin.castSucc i))
  rw [sum_add_distrib, ← mul_sum] at sum
  change ∑ i, ‖R i i‖ ≤ ∑ i, (s i - c) at total
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_castSucc] at total
  rw [Fin.sum_univ_castSucc]; dsimp only [L] at low ⊢
  have bound := mul_le_mul_of_nonneg_left h (hn L)
  change _ ≤ ∑ i, s i - 2 * c
  push_cast at total; dsimp only [L] at bound; linarith

private lemma crossing {n : ℕ} (f : Fin (n + 2) → ℝ) (q : ℝ) (lo : f 0 ≤ q)
    (hi : q ≤ f (Fin.last (n + 1))) : ∃ m : Fin (n + 1), f m.castSucc ≤ q ∧ q ≤ f m.succ := by
  induction n with
  | zero => exact ⟨0, lo, hi⟩
  | succ n ih =>
    by_cases h : q ≤ f 1
    · exact ⟨0, lo, h⟩
    · obtain ⟨m, a, b⟩ := ih (fun i ↦ f i.succ) (le_of_not_ge h) hi
      exact ⟨m.succ, a, b⟩

private lemma sum_le_cut {N : ℕ} (x : Fin N → ℝ) (I T : Finset (Fin N))
    (c : ℝ) (hi : ∀ i ∈ I, c ≤ x i) (ho : ∀ i ∉ I, x i ≤ c) (hc : T.card = I.card) :
    ∑ i ∈ T, x i ≤ ∑ i ∈ I, x i := by
  let w (i : Fin N) : ℝ := if i ∈ T then 1 else 0
  have h := weighted I x w c hi ho (fun _ ↦ by dsimp [w]; split <;> norm_num)
    (fun _ ↦ by dsimp [w]; split <;> norm_num) (by simp [w, hc])
  simpa [w, ite_mul, ← sum_filter] using h

private abbrev signedList {N : ℕ} (s : Fin N → ℝ) (p l : Fin N) (i : Fin N) :=
  if i ≤ p ∨ i = l then s i else -s i
private abbrev adjusted {N : ℕ} (s : Fin N → ℝ) (p l : Fin N) (z : ℝ) (i : Fin N) :=
  signedList s p l i - (if i = p then z else 0) - (if i = l then z else 0)

-- The unadjusted signed diagonal is `s i` for `i` up to `p` and at `l`, and `-s i` elsewhere; its
-- entries can vanish.
private lemma choose_adjustment {n : ℕ} (s x : Fin (n + 2) → ℝ) (hs : Antitone s)
    (hs₀ : ∀ i, 0 ≤ s i) (hx : Antitone x) (hx₀ : ∀ i, 0 ≤ x i)
    (pre : ∀ p, ∑ i ∈ Iic p, x i ≤ ∑ i ∈ Iic p, s i)
    (tail : ∑ i, x i - 2 * x (Fin.last (n + 1)) ≤ ∑ i, s i - 2 * s (Fin.last (n + 1))) :
    let L := Fin.last (n + 1)
    ∃ p < L, ∃ z : ℝ, 0 ≤ z ∧ z ≤ s p ∧
      let y := adjusted s p L z
      (∑ i, x i) = ∑ i, y i ∧ ∀ T : Finset _, ∃ I : Finset _,
        I.card = T.card ∧ ∑ i ∈ T, x i ≤ ∑ i ∈ I, y i := by
  classical
  intro L
  let q := ∑ i, x i
  let S := ∑ i, s i
  have top : Iic L = univ := eq_univ_of_forall (fun i ↦ mem_Iic.mpr (Fin.le_last i))
  have partition (a : Fin (n + 2) → ℝ) : ∑ i ∈ Iio L, a i + a L = ∑ i, a i := by
    rw [← top, ← insert_Iio, sum_insert (by simp)]; ring
  have qS : q ≤ S := by simpa only [top] using pre L
  have empty0 : Iio (0 : Fin (n + 2)) = ∅ := Iio_eq_empty.mpr (fun _ _ ↦ Fin.zero_le _)
  have two : 2 * s L ≤ S := by
    have h : s 0 ≤ ∑ i ∈ Iio L, s i := single_le_sum (fun i _ ↦ hs₀ i)
      (mem_Iio.mpr (show (0 : Fin (n + 2)) < L by change 0 < n + 1; omega))
    linarith [partition s, hs (Fin.zero_le L)]
  -- Successively flip the leading signs until the signed trace brackets the desired total.
  let f (j : Fin (n + 2)) := 2 * (∑ i ∈ Iio j, s i) - S + 2 * s L
  obtain ⟨m, lo, hi⟩ := crossing f q (by simpa [f, empty0] using (show -S + 2 * s L ≤ q by
    linarith [show 0 ≤ q from sum_nonneg fun i _ ↦ hx₀ i])) (by
    change q ≤ 2 * (∑ i ∈ Iio L, s i) - S + 2 * s L; linarith [partition s])
  let p := m.castSucc
  have pl : p < L := m.castSucc_lt_last
  have cuts : Iio m.succ = Iic p := by ext j; simp [p, Fin.lt_def, Fin.le_def]
  let P := ∑ i ∈ Iic p, s i
  have addp : (∑ i ∈ Iio p, s i) + s p = P := by
    dsimp [P]; rw [← insert_Iio, sum_insert (by simp)]; ring
  let z := (2 * P - S + 2 * s L - q) / 2
  change 2 * (∑ i ∈ Iio p, s i) - S + 2 * s L ≤ q at lo
  change q ≤ 2 * (∑ i ∈ Iio m.succ, s i) - S + 2 * s L at hi
  rw [cuts] at hi
  have gz : 0 ≤ z := by dsimp [z, P]; linarith
  have lz : z ≤ s p := by dsimp [z]; linarith [addp]
  refine ⟨p, pl, z, gz, lz, ?_⟩
  let y := adjusted s p L z
  have form (i) : signedList s p L i =
      (if i ∈ Iic p then 2 * s i else 0) + (if i = L then 2 * s L else 0) - s i := by
    by_cases h : i ≤ p
    · have ne := (h.trans_lt pl).ne; simp [signedList, h, ne]; ring
    · by_cases e : i = L <;> simp [signedList, h, e, not_le.mpr pl]; ring
  have total : ∑ i, y i = q := by
    have cut : (∑ i, if i ∈ Iic p then 2 * s i else 0) = 2 * P := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    simp only [y, adjusted, form, sum_sub_distrib, sum_add_distrib, cut, sum_ite_eq', mem_univ,
      ite_true]
    change 2 * P + 2 * s L - S - z - z = q; dsimp [z]; ring
  have pref : ∑ i ∈ Iic p, y i = P - z := by
    have reduced (i) (hi : i ∈ Iic p) : y i = s i - (if i = p then z else 0) := by
      have h := mem_Iic.mp hi; simp [y, adjusted, signedList, h, (h.trans_lt pl).ne]
    rw [sum_congr rfl reduced, sum_sub_distrib]; simp [P]
  refine ⟨total.symm, fun T ↦ ?_⟩
  by_cases small : T.card ≤ p.val
  · let k : Fin (n + 2) := ⟨T.card, small.trans_lt p.isLt⟩
    have kp : k ≤ p := small
    have card : (Iio k).card = T.card := Fin.card_Iio _
    refine ⟨Iio k, card, ?_⟩
    have cut := sum_le_cut x (Iio k) T (x k) (fun i h ↦ hx (mem_Iio.mp h).le)
      (fun i h ↦ hx (le_of_not_gt (fun z ↦ h (mem_Iio.mpr z)))) card.symm
    have pre' : ∑ i ∈ Iio k, x i ≤ ∑ i ∈ Iio k, s i := by
      induction k using Fin.cases with
      | zero => simp [empty0]
      | succ a =>
        have e : Iio a.succ = Iic a.castSucc := by
          ext j; simp [Fin.lt_def, Fin.le_def]
        rw [e]; exact pre _
    apply (cut.trans pre').trans_eq
    apply sum_congr rfl; intro i hi; have h := (mem_Iio.mp hi).trans_le kp
    simp [adjusted, signedList, h.le, h.ne, (h.trans pl).ne]
  -- At the one cut containing p but not the last index, use the additional signed inequality.
  by_cases middle : T.card = (Iic p).card
  · refine ⟨Iic p, middle.symm, ?_⟩
    have cut := sum_le_cut x (Iic p) T (x p) (fun i h ↦ hx (mem_Iic.mp h))
      (fun i h ↦ hx (le_of_not_ge (fun z ↦ h (mem_Iic.mpr z)))) middle
    have h : ∑ i ∈ Iic p, x i ≤ ∑ i ∈ Iio L, x i := sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ mem_Iio.mpr ((mem_Iic.mp hi).trans_lt pl)) (fun i _ _ ↦ hx₀ i)
    rw [pref]; dsimp only [z]; change q - 2 * x L ≤ S - 2 * s L at tail
    have part : (∑ i ∈ Iio L, x i) + x L = q := partition x
    linarith
  · have count : (insert L (Iic p)).card ≤ T.card := by
      rw [card_insert_of_notMem (by simp [not_le.mpr pl])]; rw [Fin.card_Iic] at middle ⊢; omega
    obtain ⟨I, contains, _, cnt⟩ := exists_subsuperset_card_eq (subset_univ _) count
      (card_le_univ T)
    refine ⟨I, cnt, (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ ↦ hx₀ i)).trans ?_⟩
    change q ≤ ∑ i ∈ I, y i
    rw [← total]
    exact sum_le_sum_of_subset_of_nonpos (subset_univ I) (fun i _ h ↦ by
      have outside : i ∉ insert L (Iic p) := fun g ↦ h (contains g)
      have e : i ≠ L ∧ ¬i ≤ p := by simpa using outside
      simp [y, adjusted, signedList, e.1, e.2, (lt_of_not_ge e.2).ne', hs₀ i])

-- A coordinate-plane rotation on both sides changes just two diagonal entries of the symmetric
-- part. Its two off-diagonal entries cancel when that part is taken.
private lemma plane_row {N : ℕ} (r : GivensRotation N) (i : Fin N) :
    r.toMatrix i = if i = r.i then Pi.single r.i r.c + Pi.single r.j r.s
      else if i = r.j then Pi.single r.i (-r.s) + Pi.single r.j r.c else Pi.single i 1 := by
  have row (j : Fin N) : (1 : RMat N) j = Pi.single j 1 := by
    ext k; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have sm (a : ℝ) (j : Fin N) : a • (1 : RMat N) j = Pi.single j a := by
    rw [row]; ext k; by_cases h : k = j <;> simp [h]
  have ne := r.ne
  by_cases h : i = r.i
  · subst i; simp [GivensRotation.toMatrix, updateRow_ne ne, sm]
  · by_cases h' : i = r.j
    · subst i; simp [GivensRotation.toMatrix, ne.symm, sm]
    · simp [GivensRotation.toMatrix, h, h', row]

private lemma plane_mul {N : ℕ} (r : GivensRotation N) (B : RMat N) (i j : Fin N) :
    (r.toMatrix * B) i j = if i = r.i then r.c * B r.i j + r.s * B r.j j
      else if i = r.j then -r.s * B r.i j + r.c * B r.j j else B i j := by
  change r.toMatrix i ⬝ᵥ B.col j = _
  rw [plane_row]; split
  · simp only [add_dotProduct, single_dotProduct, col_apply]
  · split <;> simp only [add_dotProduct, single_dotProduct, col_apply, one_mul]

private lemma plane_entry {N : ℕ} (r : GivensRotation N) (i j : Fin N) :
    r.toMatrix i j = if i = r.i then (if j = r.i then r.c else if j = r.j then r.s else 0)
      else if i = r.j then (if j = r.i then -r.s else if j = r.j then r.c else 0)
      else if j = i then 1 else 0 := by
  rw [plane_row]; have ne := r.ne
  by_cases hi : i = r.i <;> by_cases hj : i = r.j <;> by_cases h₁ : j = r.i <;>
    by_cases h₂ : j = r.j <;> simp_all [Pi.single_apply] <;> grind

private lemma plane_orth {N : ℕ} (r : GivensRotation N) : r.toMatrix ∈ orthogonalGroup _ ℝ := by
  apply (mem_orthogonalGroup_iff _ _).mpr; ext i j
  have cs := r.unit; have pl := r.ne
  simp only [plane_mul, transpose_apply, plane_entry, Matrix.one_apply]
  split_ifs <;> grind

private lemma plane_sym {N : ℕ} (r : GivensRotation N) (pl : r.i < r.j) (s : Fin N → ℝ) (z : ℝ)
    (drop : (s r.i + s r.j) * r.s ^ 2 = z) :
    let B := r.toMatrix * diagonal (signedList s r.i r.j) * r.toMatrix
    B + Bᵀ = (2 : ℝ) • diagonal (adjusted s r.i r.j z) := by
  intro B; ext i j
  have cp : (r.c ^ 2 + r.s ^ 2) * s r.i = 1 * s r.i := congrArg (· * s r.i) r.unit
  have cl : (r.c ^ 2 + r.s ^ 2) * s r.j = 1 * s r.j := congrArg (· * s r.j) r.unit
  simp only [Matrix.add_apply, transpose_apply, B, Matrix.mul_assoc, plane_mul, diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, diagonal_apply, adjusted, signedList, plane_entry]
  split_ifs <;> grind

private lemma angles (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (le : z ≤ a) :
    ∃ c t : ℝ, c ^ 2 + t ^ 2 = 1 ∧ (a + b) * t ^ 2 = z := by
  by_cases h : a + b = 0
  · exact ⟨1, 0, by norm_num, by simp; linarith⟩
  have pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  refine ⟨√(1 - z / (a + b)), √(z / (a + b)), ?_, ?_⟩
  · rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one pos]; linarith), Real.sq_sqrt (by positivity)]
    ring
  · rw [Real.sq_sqrt (by positivity)]; field_simp

private lemma orthogonal_cast {N : ℕ} (Q : RMat N) (hQ : Q ∈ orthogonalGroup _ ℝ) :
    Complex.ofRealHom.mapMatrix Q ∈ unitaryGroup _ ℂ := by
  let f := Complex.ofRealHom.mapMatrix (m := Fin N)
  have eq : (f Q)ᴴ = f Qᵀ := by ext i j; simp [f, RCLike.star_def, conjTranspose_apply]
  apply mem_unitaryGroup_iff.mpr
  change f Q * (f Q)ᴴ = 1
  rw [eq, ← map_mul, (mem_orthogonalGroup_iff _ _).mp hQ, map_one]

private lemma lift_real {N : ℕ} (P Q : RMat N) (hp : P ∈ orthogonalGroup _ ℝ)
    (hq : Q ∈ orthogonalGroup _ ℝ) (s : Fin N → ℝ) (d : Fin N → ℂ)
    (h : ∀ i, (P * diagonal s * Q) i i = ‖d i‖) :
    ∃ U V : unitaryGroup (Fin N) ℂ, ∀ i, orbit U V s i i = d i := by
  let f := Complex.ofRealHom.mapMatrix (m := Fin N)
  let P' : unitaryGroup _ ℂ := ⟨f P, orthogonal_cast P hp⟩
  let Q' : unitaryGroup _ ℂ := ⟨f Q, orthogonal_cast Q hq⟩
  choose a ha ae using fun i ↦ phase (d i)
  let D : unitaryGroup _ ℂ := ⟨diagonal a, phase_diagonal a ha⟩
  refine ⟨star D * P', star Q', fun i ↦ ?_⟩
  have dd : f (diagonal s) = diagonal (fun i ↦ (s i : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [f, h]
  have inv : star (a i) * a i = 1 := by
    simp [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
  change ((diagonal a)ᴴ * f P * diagonal (fun j ↦ (s j : ℂ)) * (f Q)ᴴᴴ) i i = _
  rw [conjTranspose_conjTranspose, ← dd, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul,
    diagonal_conjTranspose, diagonal_mul]
  change star (a i) * ↑((P * (diagonal s * Q)) i i) = _
  rw [← Matrix.mul_assoc, h, ← ae, ← mul_assoc, inv, one_mul]

private lemma sufficient {n : ℕ} (s : Fin (n + 1) → ℝ) (d : Fin (n + 1) → ℂ)
    (hs : Antitone s) (hs₀ : ∀ i, 0 ≤ s i) (hx : Antitone (fun i ↦ ‖d i‖))
    (pre : ∀ p, ∑ i ∈ Iic p, ‖d i‖ ≤ ∑ i ∈ Iic p, s i)
    (tail : ∑ i, ‖d i‖ - 2 * ‖d (Fin.last n)‖ ≤ ∑ i, s i - 2 * s (Fin.last n)) :
    ∃ U V : unitaryGroup (Fin (n + 1)) ℂ, ∀ i, orbit U V s i i = d i := by
  classical
  cases n with
  | zero =>
    have e : ‖d 0‖ = s 0 := le_antisymm (by simpa using pre 0) (by simp at tail; linarith)
    apply lift_real 1 1 (one_mem _) (one_mem _)
    intro i; have h : i = 0 := Fin.ext (by omega); subst i; simp [e]
  | succ n =>
    let L := Fin.last (n + 1)
    obtain ⟨p, pl, z, hz, low, total, maj⟩ := choose_adjustment s (fun i ↦ ‖d i‖) hs hs₀ hx
      (fun _ ↦ norm_nonneg _) pre tail
    obtain ⟨c, t, cs, drop⟩ := angles _ _ z (hs₀ p) (hs₀ L) hz low
    let rot : GivensRotation (n + 2) := ⟨p, L, pl.ne, c, t, cs⟩
    let R := rot.toMatrix
    let v := signedList s p L
    let y := adjusted s p L z
    let B := R * diagonal v * R
    have sym : B + Bᵀ = (2 : ℝ) • diagonal y := plane_sym rot pl s z drop
    have hr := plane_orth rot
    obtain ⟨Q, hQ, diag⟩ := exists_orthogonal_diagonal_of_majorization y (fun i ↦ ‖d i‖) total maj
    let a (i : Fin (n + 2)) : ℝ := if i ≤ p ∨ i = L then 1 else -1
    let D := diagonal a
    have dv : D * diagonal s = diagonal v := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; simp [a, v, signedList, ite_mul]
    have hd : D ∈ orthogonalGroup _ ℝ := by
      apply (mem_orthogonalGroup_iff _ _).mpr; rw [diagonal_transpose, diagonal_mul_diagonal,
        ← diagonal_one]; congr 1; ext i; by_cases h : i ≤ p ∨ i = L <;> simp [a, h]
    have qt : Qᵀ ∈ orthogonalGroup _ ℝ := by
      apply (mem_orthogonalGroup_iff _ _).mpr; rw [transpose_transpose];
      exact (mem_orthogonalGroup_iff' _ _).mp hQ
    apply lift_real (Qᵀ * R * D) (R * Q) (mul_mem (mul_mem qt hr) hd) (mul_mem hr hQ)
    intro i
    have e := congrArg (fun M ↦ (Qᵀ * M * Q) i i) sym
    have tr : Qᵀ * Bᵀ * Q = (Qᵀ * B * Q)ᵀ := by simp [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, tr, transpose_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, diag] at e
    have eq : Qᵀ * R * D * diagonal s * (R * Q) = Qᵀ * B * Q := by
      simp only [B, ← dv, Matrix.mul_assoc]
    rw [eq]; linarith

-- Permuting the output coordinates permutes both outer unitary factors on the left.
private lemma permute {N : ℕ} (e : Equiv.Perm (Fin N)) (s : Fin N → ℝ) (d : Fin N → ℂ)
    (h : ∃ U V : unitaryGroup (Fin N) ℂ, ∀ i, orbit U V s i i = d i) :
    ∃ U V : unitaryGroup (Fin N) ℂ, ∀ i, orbit U V s i i = d (e i) := by
  obtain ⟨U, V, eq⟩ := h
  let changeRows (W : unitaryGroup (Fin N) ℂ) : unitaryGroup (Fin N) ℂ :=
    ⟨W.val.submatrix e id, mem_unitaryGroup_iff.mpr (by
      change W.val.submatrix e (Equiv.refl _) * (W.val.submatrix e (Equiv.refl _))ᴴ = 1
      simp only [conjTranspose_submatrix, submatrix_mul_equiv,
        show W.val * W.valᴴ = 1 from mem_unitaryGroup_iff.mp W.prop, submatrix_one_equiv])⟩
  refine ⟨changeRows U, changeRows V, fun i ↦ ?_⟩
  have hdiag (P Q : unitaryGroup (Fin N) ℂ) (j : Fin N) : orbit P Q s j j =
      ∑ k, P.val j k * (s k : ℂ) * star (Q.val j k) := by
    rw [orbit, Matrix.mul_apply]; simp [mul_diagonal, conjTranspose_apply]
  simpa only [hdiag, changeRows, submatrix_apply, id_eq] using eq (e i)

end SingularDiagonal

open SingularDiagonal Finset in
/-- **Prescribed complex diagonal and singular values (Sing–Thompson).** Let $s_1\ge\cdots
\ge s_N\ge0$ and let $d$ be any complex diagonal of length $N\ge1$. Write $x$ for the moduli of
$d$ rearranged in decreasing order. There is a matrix with diagonal $d$ and singular values $s$
if and only if every prefix sum of $x$ is at most the corresponding prefix sum of $s$, and
$\sum_i x_i-2x_N\le\sum_i s_i-2s_N$. Matrices with those singular values are written
$U\operatorname{diag}(s)V^*$, where $U,V$ are unitary; the target diagonal retains its given order.

Source: J. Jasper, J. Loreaux and G. Weiss, *Thompson's theorem for compact operators and
diagonals of unitary operators*, Indiana Univ. Math. J. 67 (2018),
[DOI](https://doi.org/10.1512/iumj.2018.67.6291),
[Theorem 1.3 and Remark 1.4, p. 4](https://www.siue.edu/~jloreau/papers/thompson-jlw.pdf#page=4),
crediting R. C. Thompson [Tho77, Theorem 1 and Corollary 1] (not read). F.-Y. Sing,
Canad. Math. Bull. 19 (1976), 89–92, [DOI](https://doi.org/10.4153/CMB-1976-012-5), proves
necessity in Theorems 1–2 and the two-dimensional converse in Theorem 3. The note added in proof
on p. 92 reports the higher-dimensional converse and credits Thompson. -/
public theorem exists_diagonal_with_singularValues_iff {n : ℕ} (s : Fin (n + 1) → ℝ)
    (hs : Antitone s) (hs₀ : ∀ i, 0 ≤ s i) (d : Fin (n + 1) → ℂ) :
    (∃ U V : unitaryGroup (Fin (n + 1)) ℂ,
      (U.val * diagonal (fun i ↦ (s i : ℂ)) * V.valᴴ).diag = d) ↔
      let x := (fun i ↦ ‖d i‖) ∘ Tuple.sortDesc (fun i ↦ ‖d i‖)
      (∀ p, ∑ i ∈ Iic p, x i ≤ ∑ i ∈ Iic p, s i) ∧
        ∑ i, x i - 2 * x (Fin.last n) ≤ ∑ i, s i - 2 * s (Fin.last n) := by
  let e := Tuple.sortDesc (fun i ↦ ‖d i‖)
  constructor
  · rintro ⟨U, V, h⟩
    obtain ⟨W, Z, eq⟩ := permute e s d ⟨U, V, fun i ↦ congrFun h i⟩
    simpa only [eq, Function.comp_apply, e] using necessity W Z s hs hs₀
  · rintro ⟨pre, tail⟩
    have h := sufficient s (d ∘ e) hs hs₀ (Tuple.antitone_sortDesc (fun i ↦ ‖d i‖)) pre tail
    obtain ⟨U, V, eq⟩ := permute e.symm s (d ∘ e) h
    exact ⟨U, V, funext fun i ↦ (eq i).trans (by simp)⟩

end Matrix
