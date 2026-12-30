/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import MathlibExt.Combinatorics.Coding.ListDecoding
import CSLibExt.Coding.GuruswamiSudan
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot

/-!
# Proximity gaps and correlated agreement for Reed–Solomon codes

Over a finite field, if many points `∑ r, z ^ r * u r` of a parameterized curve are close to a
Reed–Solomon code, then the words `u r` agree with codewords on one common large set of
coordinates (`correlatedAgreement_of_proximity`), both in the unique-decoding regime and up to
the Johnson radius.
-/

namespace Cslib.CodingTheory.ReedSolomon

open scoped BigOperators Matrix
open Finset

section BW

open Polynomial

-- Column-wise degree bound for a determinant over a polynomial ring.
private theorem natDegree_det_le_of_col {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) (δ : ι → ℕ) (h : ∀ i j, (A i j).natDegree ≤ δ j) :
    A.det.natDegree ≤ ∑ j, δ j := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (natDegree_mul_le).trans ?_
  have h1 : ((Equiv.Perm.sign σ : ℤ) : R[X]).natDegree = 0 := natDegree_intCast _
  rw [h1, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h _ _)

variable {A : Type*}

-- The polynomials `E` and `N` read off a coefficient vector.
private noncomputable def bwE [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A) : A[X] :=
  ∑ j : Fin (a + 1), C (v (Sum.inl j)) * X ^ (j : ℕ)

private noncomputable def bwN [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A) : A[X] :=
  ∑ j : Fin (a + k), C (v (Sum.inr j)) * X ^ (j : ℕ)

-- The Berlekamp–Welch matrix: row `i` reads `N(βᵢ) - wᵢ E(βᵢ)`.
private def bwMat [CommRing A] {n : ℕ} (β w : Fin n → A) (a k : ℕ) :
    Matrix (Fin n) (Fin (a + 1) ⊕ Fin (a + k)) A :=
  Matrix.of fun i j ↦ Sum.elim (fun j : Fin (a + 1) ↦ -(w i * β i ^ (j : ℕ)))
    (fun j : Fin (a + k) ↦ β i ^ (j : ℕ)) j

private theorem bwMat_mulVec [CommRing A] {n a k : ℕ} (β w : Fin n → A)
    (v : Fin (a + 1) ⊕ Fin (a + k) → A) (i : Fin n) :
    (bwMat β w a k *ᵥ v) i = (bwN v).eval (β i) - w i * (bwE v).eval (β i) := by
  simp only [Matrix.mulVec, dotProduct, bwMat, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, bwE, bwN, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring

private theorem bwMat_map [CommRing A] {B : Type*} [CommRing B] (φ : A →+* B) {n : ℕ}
    (β w : Fin n → A) (a k : ℕ) :
    (bwMat β w a k).map φ = bwMat (fun i ↦ φ (β i)) (fun i ↦ φ (w i)) a k := by
  ext i j
  rcases j with j | j <;> simp [bwMat, map_neg, map_mul, map_pow]

private theorem natDegree_bwE_le [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A) :
    (bwE v).natDegree ≤ a :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)

private theorem natDegree_bwN_le [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A) :
    (bwN v).natDegree ≤ a + k - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)

private theorem coeff_bwE [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A)
    (j : Fin (a + 1)) : (bwE v).coeff j = v (Sum.inl j) := by
  simp only [bwE, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm))])
    (by simp)]
  simp

private theorem coeff_bwN [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A)
    (j : Fin (a + k)) : (bwN v).coeff j = v (Sum.inr j) := by
  simp only [bwN, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm))])
    (by simp)]
  simp

private theorem bw_eq_zero_iff [Semiring A] {a k : ℕ} (v : Fin (a + 1) ⊕ Fin (a + k) → A) :
    v = 0 ↔ bwE v = 0 ∧ bwN v = 0 := by
  constructor
  · rintro rfl
    simp [bwE, bwN]
  · rintro ⟨hE, hN⟩
    funext j
    rcases j with j | j
    · rw [← coeff_bwE v j, hE, coeff_zero, Pi.zero_apply]
    · rw [← coeff_bwN v j, hN, coeff_zero, Pi.zero_apply]

-- Every pair of polynomials within the degree budget comes from a coefficient vector.
private theorem exists_bw_vec [Semiring A] {a k : ℕ} (hk : 1 ≤ k) {E N : A[X]}
    (hE : E.natDegree ≤ a) (hN : N.natDegree ≤ a + k - 1) :
    ∃ v : Fin (a + 1) ⊕ Fin (a + k) → A, bwE v = E ∧ bwN v = N := by
  refine ⟨Sum.elim (fun j ↦ E.coeff j) (fun j ↦ N.coeff j), ?_, ?_⟩
  · ext m
    simp only [bwE, Sum.elim_inl, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hm : m < a + 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun b _ hb ↦ by
        rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm))]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun b _ ↦ by rw [ite_eq_right (by have := b.isLt; omega)]),
        coeff_eq_zero_of_natDegree_lt (by omega)]
  · ext m
    simp only [bwN, Sum.elim_inr, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hm : m < a + k
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun b _ hb ↦ by
        rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm))]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun b _ ↦ by rw [ite_eq_right (by have := b.isLt; omega)]),
        coeff_eq_zero_of_natDegree_lt (by omega)]

-- Cross-multiplication: two solutions of the same key equations on enough points.
private theorem bw_cross [Field A] {n : ℕ} {β : Fin n → A}
    (hβ : Function.Injective β) {w : Fin n → A} {I : Finset (Fin n)} {E N E' N' : A[X]}
    (h1 : ∀ i ∈ I, N.eval (β i) = w i * E.eval (β i))
    (h2 : ∀ i ∈ I, N'.eval (β i) = w i * E'.eval (β i))
    (hdeg : (E * N' - E' * N).natDegree < I.card) : E * N' = E' * N := by
  classical
  by_contra hne
  have h0 : E * N' - E' * N ≠ 0 := sub_ne_zero.mpr hne
  have hsub : I ⊆ ({i | (E * N' - E' * N).eval (β i) = 0} : Finset (Fin n)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_sub, eval_mul, h1 i hi,
      h2 i hi]
    ring
  have := (Finset.card_le_card hsub).trans (card_eval_eq_zero_le hβ h0)
  omega

end BW

section RowSelect

-- An injective matrix over a field has a nonsingular square submatrix on some choice of rows.
private theorem exists_rows_det_ne_zero {K : Type*} [Field K] {ι : Type*} :
    ∀ (c : ℕ) (M : Matrix ι (Fin c) K), (∀ v, M *ᵥ v = 0 → v = 0) →
      ∃ f : Fin c → ι, (M.submatrix f id).det ≠ 0
  | 0, M, _ => ⟨Fin.elim0, by simp⟩
  | c + 1, M, hM => by
    classical
    -- the first `c` columns are injective too
    have hM' : ∀ v, (M.submatrix id Fin.castSucc) *ᵥ v = 0 → v = 0 := by
      intro v hv
      have : M *ᵥ (Fin.snoc v 0) = 0 := by
        ext i
        have := congr_fun hv i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Pi.zero_apply] at this ⊢
        rw [Fin.sum_univ_castSucc]
        simpa using this
      have h0 := hM _ this
      funext j
      have := congr_fun h0 (Fin.castSucc j)
      simpa using this
    obtain ⟨f, hf⟩ := exists_rows_det_ne_zero c _ hM'
    by_contra hall
    push Not at hall
    -- cofactors along a last row taken from `M`
    set cof : Fin (c + 1) → K := fun j ↦
      (-1) ^ ((Fin.last c : ℕ) + (j : ℕ)) * (M.submatrix f j.succAbove).det with hcof
    have hker : M *ᵥ cof = 0 := by
      ext i
      have h := hall (Fin.snoc f i)
      rw [Matrix.det_succ_row _ (Fin.last c)] at h
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hcof, Matrix.submatrix_apply, id_eq, Fin.snoc_last]
      have : (M.submatrix (Fin.snoc f i) id).submatrix (Fin.last c).succAbove j.succAbove =
          M.submatrix f j.succAbove := by
        ext a b
        simp [Fin.succAbove_last]
      rw [this]
      ring
    have hc0 := congr_fun (hM _ hker) (Fin.last c)
    simp only [hcof, Fin.succAbove_last, Pi.zero_apply] at hc0
    have : (-1 : K) ^ ((Fin.last c : ℕ) + (Fin.last c : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hf (by simpa [this] using hc0)

end RowSelect

section Unique

open Polynomial

variable {F : Type*} [Field F]

-- The words `wᵢ(Z) = ∑ r, Z ^ r * u r i`, as polynomials in the curve parameter `Z`.
private noncomputable def wZ {n l : ℕ} (u : Fin l → Fin n → F) (i : Fin n) : F[X] :=
  ∑ r : Fin l, C (u r i) * X ^ (r : ℕ)

private theorem eval_wZ {n l : ℕ} (u : Fin l → Fin n → F) (i : Fin n) (z : F) :
    (wZ u i).eval z = ∑ r : Fin l, z ^ (r : ℕ) * u r i := by
  simp only [wZ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private theorem natDegree_wZ_le {n l : ℕ} (u : Fin l → Fin n → F) (i : Fin n) :
    (wZ u i).natDegree ≤ l - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun r _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

-- A good scalar gives a nonzero solution of the key equations at that scalar.
private theorem exists_bw_sol_of_good [DecidableEq F] {n k l e : ℕ} {α : Fin n → F} (hk : 1 ≤ k)
    (u : Fin l → Fin n → F) {z : F}
    (hz : ∃ v ∈ code α k, hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ v : Fin (e + 1) ⊕ Fin (e + k) → F, v ≠ 0 ∧
      bwMat α (fun i ↦ (wZ u i).eval z) e k *ᵥ v = 0 := by
  obtain ⟨c, hc, hdist⟩ := hz
  obtain ⟨p, hp, rfl⟩ := mem_code.mp hc
  obtain ⟨Q, E, hmon, hdegE, hdegQ, hkey⟩ := exists_isKeySolution α hp hdist
  have hQ : Q.natDegree ≤ e + k - 1 := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · have := (natDegree_lt_iff_degree_lt hQ0).mpr hdegQ
      omega
  obtain ⟨v, hvE, hvN⟩ := exists_bw_vec hk hdegE.le hQ
  refine ⟨v, fun h ↦ hmon.ne_zero ?_, ?_⟩
  · rw [← hvE, ((bw_eq_zero_iff v).mp h).1]
  · ext i
    rw [bwMat_mulVec, hvE, hvN, hkey i, eval_wZ, Pi.zero_apply, sub_self]

-- Step 1: the key equations over `F(Z)` have a nonzero solution.
private theorem exists_bw_sol_ratFunc [DecidableEq F] {n k l e : ℕ} {α : Fin n → F} (hk : 1 ≤ k)
    (u : Fin l → Fin n → F) (T : Finset F) (hT : (l - 1) * (e + 1) < T.card)
    (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ v : Fin (e + 1) ⊕ Fin (e + k) → RatFunc F, v ≠ 0 ∧
      bwMat (fun i ↦ algebraMap F[X] (RatFunc F) (C (α i)))
        (fun i ↦ algebraMap F[X] (RatFunc F) (wZ u i)) e k *ᵥ v = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set φ := algebraMap F[X] (RatFunc F) with hφ
  set MR : Matrix (Fin n) (Fin (e + 1) ⊕ Fin (e + k)) F[X] :=
    bwMat (fun i ↦ C (α i)) (wZ u) e k with hMR
  set σ : Fin (e + 1) ⊕ Fin (e + k) ≃ Fin ((e + 1) + (e + k)) := finSumFinEquiv with hσ
  have hinj : ∀ v, ((MR.map φ).submatrix id σ.symm) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm] at hv
    by_contra hv0
    refine hcon (v ∘ σ) (fun h ↦ hv0 ?_) ?_
    · funext j
      have := congr_fun h (σ.symm j)
      simpa using this
    · rw [hMR, bwMat_map] at hv
      simpa using hv
  obtain ⟨f, hf⟩ := exists_rows_det_ne_zero _ _ hinj
  set D := (MR.submatrix f σ.symm).det with hD
  have hDne : D ≠ 0 := by
    intro h0
    apply hf
    have : φ D = (((MR.map φ).submatrix id σ.symm).submatrix f id).det := by
      rw [hD, RingHom.map_det]
      rfl
    rw [← this, h0, map_zero]
  have hdeg : D.natDegree ≤ (l - 1) * (e + 1) := by
    have h1 := natDegree_det_le_of_col (MR.submatrix f σ.symm)
      (fun j ↦ Sum.elim (fun _ ↦ l - 1) (fun _ ↦ 0) (σ.symm j)) (fun i j ↦ by
        simp only [Matrix.submatrix_apply, hMR, bwMat, Matrix.of_apply]
        rcases σ.symm j with j' | j'
        · simp only [Sum.elim_inl, natDegree_neg]
          refine natDegree_mul_le.trans ?_
          rw [← C_pow, natDegree_C, add_zero]
          exact natDegree_wZ_le u _
        · simp only [Sum.elim_inr]
          rw [← C_pow, natDegree_C])
    refine h1.trans (le_of_eq ?_)
    rw [Equiv.sum_comp σ.symm (fun j ↦ Sum.elim (fun _ ↦ l - 1) (fun _ ↦ 0) j),
      Fintype.sum_sum_type]
    simp [mul_comm]
  have hroot : ∀ z ∈ T, D.eval z = 0 := by
    intro z hz
    obtain ⟨v, hv0, hv⟩ := exists_bw_sol_of_good (e := e) hk u (hgood z hz)
    have hmap : MR.map (evalRingHom z) = bwMat α (fun i ↦ (wZ u i).eval z) e k := by
      rw [hMR, bwMat_map]
      simp
    have : (evalRingHom z) D = 0 := by
      rw [hD, RingHom.map_det]
      change ((MR.map (evalRingHom z)).submatrix f σ.symm).det = 0
      rw [hmap]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v ∘ σ.symm, fun h ↦ hv0 ?_, ?_⟩
      · funext j
        have := congr_fun h (σ j)
        simpa using this
      · rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
        ext i
        simp [Function.comp_def, hv]
    simpa using this
  exact hDne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D T hroot (by omega))

-- `(H, a)` is admissible when the key equations with budget `a` off `H` have a nonzero solution.
private def BWGood {A : Type*} [CommRing A] {n : ℕ} (β w : Fin n → A) (k e a : ℕ) : Prop :=
  ∃ H : Finset (Fin n), H.card + a ≤ e ∧ ∃ v : Fin (a + 1) ⊕ Fin (a + k) → A, v ≠ 0 ∧
    ∀ i ∉ H, (bwMat β w a k *ᵥ v) i = 0

private theorem bwGood_of_poly {A : Type*} [Field A] {n k e a : ℕ} {β w : Fin n → A}
    (hk : 1 ≤ k) {H : Finset (Fin n)} (hH : H.card + a ≤ e) {E N : A[X]} (hE0 : E ≠ 0)
    (hEdeg : E.natDegree ≤ a) (hNdeg : N.natDegree ≤ a + k - 1)
    (hkey : ∀ i ∉ H, N.eval (β i) = w i * E.eval (β i)) : BWGood β w k e a := by
  obtain ⟨v, hvE, hvN⟩ := exists_bw_vec hk hEdeg hNdeg
  refine ⟨H, hH, v, fun h ↦ hE0 ?_, fun i hi ↦ ?_⟩
  · rw [← hvE, ((bw_eq_zero_iff v).mp h).1]
  · rw [bwMat_mulVec, hvE, hvN, hkey i hi, sub_self]

-- Dividing a solution by a common factor that has no root at the remaining points.
private theorem bwGood_of_dvd {A : Type*} [Field A] {n k e a : ℕ} {β w : Fin n → A}
    (hk : 1 ≤ k) {H : Finset (Fin n)} {E N q : A[X]} (hqa : q.natDegree ≤ a) (hE0 : E ≠ 0)
    (hEdeg : E.natDegree ≤ a) (hNdeg : N.natDegree ≤ a + k - 1) (hqE : q ∣ E) (hqN : q ∣ N)
    (hH : H.card + (a - q.natDegree) ≤ e)
    (hkey : ∀ i ∉ H, N.eval (β i) = w i * E.eval (β i)) (hqi : ∀ i ∉ H, q.eval (β i) ≠ 0) :
    BWGood β w k e (a - q.natDegree) := by
  obtain ⟨E', rfl⟩ := hqE
  obtain ⟨N', rfl⟩ := hqN
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hE0
  have hE'0 : E' ≠ 0 := right_ne_zero_of_mul hE0
  refine bwGood_of_poly (N := N') hk hH hE'0 ?_ ?_ fun i hi ↦ ?_
  · rw [natDegree_mul hq0 hE'0] at hEdeg
    omega
  · rcases eq_or_ne N' 0 with rfl | hN'0
    · simp
    · rw [natDegree_mul hq0 hN'0] at hNdeg
      omega
  · have h := hkey i hi
    simp only [eval_mul] at h
    exact mul_left_cancel₀ (hqi i hi) (by rw [h]; ring)

-- Properties of a solution with the least budget.
private theorem bw_min_props {A : Type*} [Field A] {n k e : ℕ}
    {β w : Fin n → A} (hβ : Function.Injective β) (hk : 1 ≤ k) (h2e : 2 * e + k ≤ n) {a : ℕ}
    (hmin : ∀ b < a, ¬ BWGood β w k e b) {H : Finset (Fin n)} (hHa : H.card + a ≤ e)
    {v : Fin (a + 1) ⊕ Fin (a + k) → A} (hv0 : v ≠ 0)
    (hv : ∀ i ∉ H, (bwMat β w a k *ᵥ v) i = 0) :
    bwE v ≠ 0 ∧ (∀ i ∉ H, (bwE v).eval (β i) ≠ 0) ∧ IsCoprime (bwE v) (bwN v) ∧
      ((bwE v).natDegree = a ∨ (bwN v).natDegree = a + k - 1) := by
  classical
  set E := bwE v with hE
  set N := bwN v with hN
  have hkey : ∀ i ∉ H, N.eval (β i) = w i * E.eval (β i) := fun i hi ↦ by
    have := hv i hi
    rw [bwMat_mulVec] at this
    exact sub_eq_zero.mp this
  have hEdeg : E.natDegree ≤ a := natDegree_bwE_le v
  have hNdeg : N.natDegree ≤ a + k - 1 := natDegree_bwN_le v
  -- `E ≠ 0`
  have hE0 : E ≠ 0 := by
    intro h0
    apply hv0
    rw [bw_eq_zero_iff]
    refine ⟨h0, ?_⟩
    by_contra hN0
    have hsub : (univ \ H) ⊆ ({i | N.eval (β i) = 0} : Finset (Fin n)) := by
      intro i hi
      simp only [mem_sdiff, mem_univ, true_and] at hi
      simp [hkey i hi, h0]
    have h1 := (card_le_card hsub).trans (card_eval_eq_zero_le hβ hN0)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    omega
  -- `E` has no root at the remaining points
  have hroot : ∀ i ∉ H, E.eval (β i) ≠ 0 := by
    intro j hj hEj
    have ha : 1 ≤ a := by
      by_contra ha
      have h0 : E.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hEj
      exact hE0 (by rw [eq_C_of_natDegree_eq_zero h0, hEj, C_0])
    have hNj : N.eval (β j) = 0 := by rw [hkey j hj, hEj, mul_zero]
    have hq : (X - C (β j)).natDegree = 1 := natDegree_X_sub_C _
    refine hmin (a - (X - C (β j)).natDegree) (by omega)
      (bwGood_of_dvd (H := insert j H) hk (by omega) hE0 hEdeg hNdeg
        (dvd_iff_isRoot.mpr hEj) (dvd_iff_isRoot.mpr hNj) ?_ ?_ ?_)
    · rw [hq, card_insert_of_notMem hj]
      omega
    · intro i hi
      exact hkey i fun h ↦ hi (mem_insert_of_mem h)
    · intro i hi
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h ↦ hi (by rw [hβ h]; exact mem_insert_self _ _)
  refine ⟨hE0, hroot, ?_, ?_⟩
  · refine isCoprime_of_irreducible_dvd (fun h ↦ hE0 h.1) fun q hq hqE hqN ↦ ?_
    have hqdeg : 1 ≤ q.natDegree :=
      Nat.one_le_iff_ne_zero.mpr fun h ↦ hq.not_isUnit (by
        rw [eq_C_of_natDegree_eq_zero h]
        refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hq.ne_zero ?_)
        rw [eq_C_of_natDegree_eq_zero h, h0, C_0])
    have hqa : q.natDegree ≤ a := (natDegree_le_of_dvd hqE hE0).trans hEdeg
    refine hmin (a - q.natDegree) (by omega)
      (bwGood_of_dvd hk hqa hE0 hEdeg hNdeg hqE hqN (by omega) hkey fun i hi hqi ↦ ?_)
    exact hroot i hi (eval_eq_zero_of_dvd_of_eval_eq_zero hqE hqi)
  · by_contra hdeg
    push Not at hdeg
    have ha : 1 ≤ a := by
      by_contra ha
      exact hdeg.1 (by omega)
    exact hmin (a - 1) (by omega) (bwGood_of_poly hk (by omega) hE0 (by omega) (by omega) hkey)

private theorem mulVec_split {R ι κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ R) (y : κ → R) (i : ι) (j₀ : κ) :
    (M *ᵥ y) i = M i j₀ * y j₀ + ∑ t : {j // j ≠ j₀}, M i t.1 * y t.1 := by
  simp only [Matrix.mulVec, dotProduct]
  exact Fintype.sum_eq_add_sum_subtype_ne _ j₀

-- Cramer's rule with degree bounds: a one-dimensional kernel over `F(Z)`, cut out by `#J` rows,
-- has a polynomial generator whose entries have degrees bounded by complementary column sums.
private theorem exists_poly_kernel {ι κ : Type*} [Fintype κ]
    (MR : Matrix ι κ F[X]) (δ : κ → ℕ) (hδ : ∀ i j, (MR i j).natDegree ≤ δ j)
    (J : Finset ι) (v : κ → RatFunc F) (j₀ : κ) (hvj₀ : v j₀ ≠ 0)
    (hJcard : J.card + 1 = Fintype.card κ)
    (huniq : ∀ v' : κ → RatFunc F,
      (∀ i ∈ J, ((MR.map (algebraMap F[X] (RatFunc F))) *ᵥ v') i = 0) →
        ∃ g : RatFunc F, v' = g • v) :
    ∃ w : κ → F[X], ∃ c : RatFunc F, c ≠ 0 ∧
      (fun j ↦ algebraMap F[X] (RatFunc F) (w j)) = c • v ∧
      ∀ j, (w j).natDegree + δ j ≤ ∑ j', δ j' := by
  classical
  set φ := algebraMap F[X] (RatFunc F) with hφ
  have hcard : Fintype.card {j // j ≠ j₀} = Fintype.card J := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    omega
  set eJ : {j // j ≠ j₀} ≃ J := Fintype.equivOfCardEq hcard with heJ
  set B : Matrix {j // j ≠ j₀} {j // j ≠ j₀} F[X] := fun s t ↦ MR (eJ s) t.1 with hB
  set b : {j // j ≠ j₀} → F[X] := fun s ↦ -MR (eJ s) j₀ with hb
  set d := B.det with hd
  set x := B.cramer b with hx
  set w : κ → F[X] := fun j ↦ if h : j = j₀ then d else x ⟨j, h⟩ with hw
  have hwJ : ∀ s, (MR *ᵥ w) (eJ s) = 0 := by
    intro s
    rw [mulVec_split _ _ _ j₀]
    have h1 := congr_fun (Matrix.mulVec_cramer B b) s
    simp only [Matrix.mulVec, dotProduct, hB, Pi.smul_apply, smul_eq_mul, hb] at h1
    simp only [hw, ↓reduceDIte]
    have h2 : ∑ t : {j // j ≠ j₀}, MR (eJ s) t.1 * (if h : t.1 = j₀ then d else x ⟨t.1, h⟩) =
        ∑ t : {j // j ≠ j₀}, MR (eJ s) t.1 * x t :=
      Finset.sum_congr rfl fun t _ ↦ by rw [dite_eq_right t.2]
    rw [h2, h1]
    ring
  have hmapJ : ∀ y : κ → F[X], (∀ s, (MR *ᵥ y) (eJ s) = 0) →
      ∀ i ∈ J, ((MR.map φ) *ᵥ fun j ↦ φ (y j)) i = 0 := by
    intro y hy i hi
    have := hy (eJ.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply] at this
    have h2 := congr_arg φ this
    rw [map_zero, RingHom.map_mulVec] at h2
    exact h2
  obtain ⟨c, hc⟩ := huniq _ (hmapJ w hwJ)
  -- `d ≠ 0`
  have hd0 : φ d ≠ 0 := by
    intro h0
    have hdet : (B.map φ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hd, h0]
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set v' : κ → RatFunc F := fun j ↦ if h : j = j₀ then 0 else y ⟨j, h⟩ with hv'
    obtain ⟨g, hg⟩ := huniq v' fun i hi ↦ by
      rw [mulVec_split _ _ _ j₀]
      have h3 := congr_fun hy (eJ.symm ⟨i, hi⟩)
      have h4 : ∀ t : {j // j ≠ j₀}, (B.map φ) (eJ.symm ⟨i, hi⟩) t = (MR.map φ) i t.1 := by
        intro t
        change φ (MR (eJ (eJ.symm ⟨i, hi⟩)) t.1) = φ (MR i t.1)
        rw [Equiv.apply_symm_apply]
      simp only [Matrix.mulVec, dotProduct, h4, Pi.zero_apply] at h3
      simp only [hv', ↓reduceDIte, mul_zero, zero_add]
      rw [← h3]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [dite_eq_right t.2]
    have hg0 : g = 0 := by
      have := congr_fun hg j₀
      simp only [hv', ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hvj₀
    apply hy0
    funext t
    have := congr_fun hg t.1
    simp only [hv', dite_eq_right t.2, hg0, zero_smul, Pi.zero_apply] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    have := congr_fun hc j₀
    simp only [hw, ↓reduceDIte, h0, zero_smul, Pi.zero_apply] at this
    exact hd0 this
  refine ⟨w, c, hc0, hc, fun j ↦ ?_⟩
  have hsum : ∑ j', δ j' = δ j₀ + ∑ t : {j // j ≠ j₀}, δ t.1 :=
    Fintype.sum_eq_add_sum_subtype_ne _ j₀
  by_cases hj : j = j₀
  · subst hj
    simp only [hw, ↓reduceDIte]
    have := natDegree_det_le_of_col B (fun t ↦ δ t.1) fun s t ↦ hδ _ _
    rw [← hd] at this
    omega
  · simp only [hw, dite_eq_right hj]
    rw [hx, Matrix.cramer_apply]
    set t₀ : {j // j ≠ j₀} := ⟨j, hj⟩ with ht₀
    have h1 := natDegree_det_le_of_col (B.updateCol t₀ b)
      (fun t ↦ if t = t₀ then δ j₀ else δ t.1) fun s t ↦ by
        by_cases ht : t = t₀
        · subst ht
          rw [Matrix.updateCol_self, ite_eq_left rfl]
          simp only [hb, natDegree_neg]
          exact hδ _ _
        · rw [Matrix.updateCol_ne ht, ite_eq_right ht]
          exact hδ _ _
    have h2 : ∑ t : {j // j ≠ j₀}, (if t = t₀ then δ j₀ else δ t.1) + δ j =
        ∑ t : {j // j ≠ j₀}, δ t.1 + δ j₀ := by
      rw [← Finset.add_sum_erase _ _ (mem_univ t₀),
        ← Finset.add_sum_erase _ (fun t : {j // j ≠ j₀} ↦ δ t.1) (mem_univ t₀), ite_eq_left rfl,
        Finset.sum_congr rfl fun t ht ↦ ite_eq_right (ne_of_mem_erase ht)]
      simp only [ht₀]
      ring
    omega

private theorem bwE_sub {A : Type*} [CommRing A] {a k : ℕ} (v v' : Fin (a + 1) ⊕ Fin (a + k) → A) :
    bwE (v - v') = bwE v - bwE v' := by
  simp [bwE, Finset.sum_sub_distrib, sub_mul]

private theorem bwN_sub {A : Type*} [CommRing A] {a k : ℕ} (v v' : Fin (a + 1) ⊕ Fin (a + k) → A) :
    bwN (v - v') = bwN v - bwN v' := by
  simp [bwN, Finset.sum_sub_distrib, sub_mul]

private theorem bwE_smul {A : Type*} [CommRing A] {a k : ℕ} (g : A)
    (v : Fin (a + 1) ⊕ Fin (a + k) → A) : bwE (g • v) = C g * bwE v := by
  simp [bwE, Finset.mul_sum, mul_assoc]

private theorem bwN_smul {A : Type*} [CommRing A] {a k : ℕ} (g : A)
    (v : Fin (a + 1) ⊕ Fin (a + k) → A) : bwN (g • v) = C g * bwN v := by
  simp [bwN, Finset.mul_sum, mul_assoc]

private theorem bwE_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {a k : ℕ}
    (v : Fin (a + 1) ⊕ Fin (a + k) → A) : (bwE v).map φ = bwE (fun j ↦ φ (v j)) := by
  simp [bwE, Polynomial.map_sum]

private theorem bwN_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {a k : ℕ}
    (v : Fin (a + 1) ⊕ Fin (a + k) → A) : (bwN v).map φ = bwN (fun j ↦ φ (v j)) := by
  simp [bwN, Polynomial.map_sum]

-- With a coprime solution of exact degree, the solutions on `2a + k` points form a line.
private theorem bw_uniq_on {A : Type*} [Field A] {n k a : ℕ} {β w : Fin n → A}
    (hβ : Function.Injective β) (hk : 1 ≤ k) {J : Finset (Fin n)} (hJ : 2 * a + k ≤ J.card)
    {v : Fin (a + 1) ⊕ Fin (a + k) → A} (hE0 : bwE v ≠ 0)
    (hcop : IsCoprime (bwE v) (bwN v))
    (hdeg : (bwE v).natDegree = a ∨ (bwN v).natDegree = a + k - 1)
    (hv : ∀ i ∈ J, (bwMat β w a k *ᵥ v) i = 0)
    (v' : Fin (a + 1) ⊕ Fin (a + k) → A) (hv' : ∀ i ∈ J, (bwMat β w a k *ᵥ v') i = 0) :
    ∃ g : A, v' = g • v := by
  set E := bwE v
  set N := bwN v
  set E' := bwE v'
  set N' := bwN v'
  have key : ∀ (u : Fin (a + 1) ⊕ Fin (a + k) → A), (∀ i ∈ J, (bwMat β w a k *ᵥ u) i = 0) →
      ∀ i ∈ J, (bwN u).eval (β i) = w i * (bwE u).eval (β i) := fun u hu i hi ↦ by
    have := hu i hi
    rw [bwMat_mulVec] at this
    exact sub_eq_zero.mp this
  have hcross : E * N' = E' * N := by
    refine bw_cross hβ (key v hv) (key v' hv') ?_
    have h1 : E.natDegree ≤ a := natDegree_bwE_le v
    have h2 : N'.natDegree ≤ a + k - 1 := natDegree_bwN_le v'
    have h3 : E'.natDegree ≤ a := natDegree_bwE_le v'
    have h4 : N.natDegree ≤ a + k - 1 := natDegree_bwN_le v
    refine (natDegree_sub_le _ _).trans_lt ?_
    refine max_lt (natDegree_mul_le.trans_lt ?_) (natDegree_mul_le.trans_lt ?_) <;> omega
  obtain ⟨q, hq⟩ : E ∣ E' := hcop.dvd_of_dvd_mul_right ⟨N', by rw [hcross, mul_comm]⟩
  have hN' : N' = q * N := by
    apply mul_left_cancel₀ hE0
    rw [hcross, hq]
    ring
  have hq0 : q.natDegree = 0 := by
    rcases eq_or_ne q 0 with rfl | hq00
    · simp
    rcases hdeg with h | h
    · have := natDegree_bwE_le v'
      change E'.natDegree ≤ a at this
      rw [hq, natDegree_mul hE0 hq00, h] at this
      omega
    · rcases eq_or_ne N 0 with hN0 | hN0
      · -- `IsCoprime E 0` makes `E` a unit
        have hu : IsUnit E := by rw [hN0] at hcop; exact isCoprime_zero_right.mp hcop
        have hE : E.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
        have := natDegree_bwE_le v'
        change E'.natDegree ≤ a at this
        rw [hN0, natDegree_zero] at h
        rw [hq, natDegree_mul hE0 hq00, hE] at this
        omega
      · have := natDegree_bwN_le v'
        change N'.natDegree ≤ a + k - 1 at this
        rw [hN', natDegree_mul hq00 hN0, h] at this
        omega
  refine ⟨q.coeff 0, ?_⟩
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq0
  have h0 : v' - q.coeff 0 • v = 0 := by
    rw [bw_eq_zero_iff, bwE_sub, bwN_sub, bwE_smul, bwN_smul]
    refine ⟨?_, ?_⟩
    · change E' - C (q.coeff 0) * E = 0
      rw [hq, ← hqC, mul_comm, sub_self]
    · change N' - C (q.coeff 0) * N = 0
      rw [hN', ← hqC, sub_self]
  exact sub_eq_zero.mp h0

-- Degree of a resultant of polynomials with polynomial coefficients.
private theorem natDegree_resultant_le {R : Type*} [CommRing R] (f g : R[X][X]) (m q Df Dg : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ Df) (hg : ∀ i, (g.coeff i).natDegree ≤ Dg) :
    (resultant f g m q).natDegree ≤ m * Dg + q * Df := by
  classical
  have h := natDegree_det_le_of_col (sylvester f g m q)
    (fun j ↦ Fin.addCases (fun _ ↦ Dg) (fun _ ↦ Df) j) fun i j ↦ by
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) j
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hg _
        · simp
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hf _
        · simp
  refine h.trans (le_of_eq ?_)
  rw [Fin.sum_univ_add]
  simp

-- A resultant vanishes to order `m` at `z` when `g ≡ f p` modulo `Z - z`.
private theorem X_sub_C_pow_dvd_resultant (f g : F[X][X]) (p : F[X]) (m q : ℕ) (z : F)
    (hfm : f.natDegree ≤ m) (hpq : p.natDegree + m ≤ q)
    (hz : (g - f * p.map C).map (evalRingHom z) = 0) :
    (X - C z) ^ m ∣ resultant f g m q := by
  set D := g - f * p.map C with hD
  have hdvd : C (X - C z) ∣ D := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congr_arg (fun r ↦ r.coeff i) hz
    simp only [coeff_map, coeff_zero, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨U, hU⟩ := hdvd
  have hg : g = D + f * p.map C := by rw [hD]; ring
  rw [hg, resultant_add_mul_right _ _ _ _ _ (by rwa [natDegree_map_eq_of_injective
    C_injective]) hfm, hU, resultant_C_mul_right]
  exact dvd_mul_right _ _

-- The resultant of a coprime pair with an exact degree, taken with the budget degrees.
private theorem resultant_ne_zero_of_budget {A : Type*} [Field A] {a k : ℕ} (hk : 1 ≤ k)
    {E N : A[X]} (hE0 : E ≠ 0) (hEa : E.natDegree ≤ a) (hNa : N.natDegree ≤ a + k - 1)
    (hcop : IsCoprime E N) (hdeg : E.natDegree = a ∨ N.natDegree = a + k - 1) :
    resultant E N a (a + k - 1) ≠ 0 := by
  have hres := resultant_ne_zero E N hcop
  have case1 : E.natDegree = a → resultant E N a (a + k - 1) ≠ 0 := by
    intro h
    have : a + k - 1 = N.natDegree + (a + k - 1 - N.natDegree) := by omega
    rw [this, resultant_add_right_deg _ _ _ _ _ le_rfl, ← h]
    refine mul_ne_zero (pow_ne_zero _ ?_) hres
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hE0
  rcases hdeg with h | h
  · exact case1 h
  · rcases eq_or_ne N 0 with hN0 | hN0
    · have hu : IsUnit E := by rw [hN0] at hcop; exact isCoprime_zero_right.mp hcop
      have hE : E.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      rw [hN0, natDegree_zero] at h
      exact case1 (by omega)
    · obtain ⟨j, hj⟩ : ∃ j, a = E.natDegree + j := ⟨a - E.natDegree, by omega⟩
      have e1 : resultant E N a (a + k - 1) = resultant E N (E.natDegree + j) N.natDegree := by
        rw [← hj, h]
      rw [e1, resultant_add_left_deg _ _ _ _ _ le_rfl]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_)) hres
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hN0

private theorem coeff_sum_fin {A : Type*} [Semiring A] {l : ℕ} (c : Fin l → A) (r : Fin l) :
    (∑ s : Fin l, C (c s) * X ^ (s : ℕ)).coeff r = c r := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb (Fin.ext h.symm))])
    (by simp)]
  simp

-- From an interpolating polynomial over `F(Z)` to correlated agreement.
private theorem ca_of_interp {n k l : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (u : Fin l → Fin n → F) (S : Finset (Fin n)) (hkS : k ≤ S.card)
    (P : (RatFunc F)[X]) (hP : P.natDegree < k)
    (hPS : ∀ i ∈ S, P.eval (algebraMap F[X] (RatFunc F) (C (α i))) =
      algebraMap F[X] (RatFunc F) (wZ u i)) :
    ∃ c : Fin l → Fin n → F, (∀ r, c r ∈ code α k) ∧ ∀ r, ∀ i ∈ S, u r i = c r i := by
  classical
  set φ := algebraMap F[X] (RatFunc F) with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  set ψ : F →+* RatFunc F := φ.comp C with hψ
  obtain ⟨J, hJS, hJk⟩ := exists_subset_card_eq hkS
  have hinj : Set.InjOn α J := hα.injOn
  set cr : Fin l → F[X] := fun r ↦ Lagrange.interpolate J α (fun j ↦ u r j) with hcr
  have hcrdeg : ∀ r, (cr r).degree < k := fun r ↦ by
    rw [← hJk]
    exact Lagrange.degree_interpolate_lt _ hinj
  have hcrnat : ∀ r, (cr r).natDegree < k := fun r ↦ by
    rcases eq_or_ne (cr r) 0 with h | h
    · rw [h, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h).mpr (hcrdeg r)
  refine ⟨fun r ↦ encode α (cr r), fun r ↦ encode_mem_code α (hcrdeg r), ?_⟩
  set Ch : (RatFunc F)[X] := ∑ r : Fin l, C (φ (X ^ (r : ℕ))) * (cr r).map ψ with hCh
  have hChdeg : Ch.natDegree < k := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun r _ ↦ ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map_eq_of_injective (RingHom.injective ψ)]
    have := hcrnat r
    omega
  have hChev : ∀ i, Ch.eval (ψ (α i)) = φ (∑ r : Fin l, C ((cr r).eval (α i)) * X ^ (r : ℕ)) := by
    intro i
    simp only [hCh, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply, map_sum,
      map_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm]
    rfl
  have hagree : P = Ch := by
    by_contra hne
    have h0 : P - Ch ≠ 0 := sub_ne_zero.mpr hne
    have hsub : J ⊆ ({i | (P - Ch).eval (ψ (α i)) = 0} : Finset (Fin n)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, eval_sub]
      rw [hChev, sub_eq_zero]
      change P.eval (φ (C (α j))) = _
      rw [hPS j (hJS hj)]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [hcr, Lagrange.eval_interpolate_at_node _ hinj hj]
    have hψα : Function.Injective fun i ↦ ψ (α i) := (RingHom.injective ψ).comp hα
    have h1 := (card_le_card hsub).trans (card_eval_eq_zero_le hψα h0)
    have h2 : (P - Ch).natDegree < k :=
      (natDegree_sub_le _ _).trans_lt (max_lt hP hChdeg)
    omega
  intro r i hi
  have h1 := hPS i hi
  rw [hagree] at h1
  change Ch.eval (ψ (α i)) = _ at h1
  rw [hChev] at h1
  have h2 := congr_arg (fun p ↦ p.coeff r) (hφinj h1)
  simp only [coeff_sum_fin] at h2
  rw [wZ, coeff_sum_fin] at h2
  simp only [encode]
  exact h2.symm

-- The good scalars against the resultant.
private theorem card_le_of_res {a k L : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (Et Nt : F[X][X])
    (hEdeg : Et.natDegree ≤ a) (hEc : ∀ m, (Et.coeff m).natDegree ≤ L * a)
    (hNc : ∀ m, (Nt.coeff m).natDegree ≤ L * (a + 1))
    (hres : resultant Et Nt a (a + k - 1) ≠ 0) (T : Finset F)
    (hT : ∀ z ∈ T, ∃ p : F[X], p.natDegree + a ≤ a + k - 1 ∧
      (Nt - Et * p.map C).map (evalRingHom z) = 0) :
    T.card ≤ L * (2 * a + k) := by
  classical
  have hdvd : ∏ z ∈ T, (X - C z) ^ a ∣ resultant Et Nt a (a + k - 1) := by
    refine Finset.prod_dvd_of_coprime ?_ fun z hz ↦ ?_
    · intro z _ z' _ hzz'
      exact ((pairwise_coprime_X_sub_C (fun _ _ h ↦ h)) hzz').pow
    · obtain ⟨p, hp, hpz⟩ := hT z hz
      exact X_sub_C_pow_dvd_resultant Et Nt p a (a + k - 1) z hEdeg hp hpz
  have h1 := natDegree_le_of_dvd hdvd hres
  rw [natDegree_prod_of_monic _ _ fun z _ ↦ (monic_X_sub_C z).pow a] at h1
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at h1
  have h2 := natDegree_resultant_le Et Nt a (a + k - 1) (L * a) (L * (a + 1)) hEc hNc
  have h3 : T.card * a ≤ (L * (2 * a + k)) * a := by
    have : a * (L * (a + 1)) + (a + k - 1) * (L * a) = (L * (2 * a + k)) * a := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [show a + (k' + 1) - 1 = a + k' by omega]
      ring
    omega
  exact Nat.le_of_mul_le_mul_right h3 ha

-- At a good scalar, the specialized solution is the decoded codeword times its `E`.
private theorem spec_eq [DecidableEq F] {n k l e a : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (h2e : 2 * e + k ≤ n) (u : Fin l → Fin n → F)
    {H : Finset (Fin n)} (hHa : H.card + a ≤ e) (vt : Fin (a + 1) ⊕ Fin (a + k) → F[X])
    (hvt : ∀ i ∉ H, (bwMat (fun i ↦ C (α i)) (wZ u) a k *ᵥ vt) i = 0) {z : F}
    (hz : ∃ v ∈ code α k, hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ p : F[X], p.natDegree + a ≤ a + k - 1 ∧
      (bwN vt - bwE vt * p.map C).map (evalRingHom z) = 0 := by
  classical
  obtain ⟨c, hc, hdist⟩ := hz
  obtain ⟨p, hp, rfl⟩ := mem_code.mp hc
  obtain ⟨Q, E, hsol⟩ := exists_isKeySolution α hp hdist
  have hQ := eq_mul_of_isKeySolution hα h2e hp hdist hsol
  obtain ⟨hmon, hdegE, hdegQ, hkey⟩ := hsol
  have hpdeg : p.natDegree ≤ k - 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have := (natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
  have hQdeg : Q.natDegree ≤ e + k - 1 := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · have := (natDegree_lt_iff_degree_lt hQ0).mpr hdegQ
      omega
  refine ⟨p, by omega, ?_⟩
  set ψ := evalRingHom z with hψ
  have hkeyz : ∀ i ∈ (univ \ H), ((bwN vt).map ψ).eval (α i) =
      (∑ r : Fin l, z ^ (r : ℕ) * u r i) * ((bwE vt).map ψ).eval (α i) := by
    intro i hi
    have hiH : i ∉ H := (mem_sdiff.mp hi).2
    have h1 := congr_arg ψ (hvt i hiH)
    rw [map_zero, RingHom.map_mulVec, bwMat_map, bwMat_mulVec] at h1
    rw [bwN_map, bwE_map, ← eval_wZ]
    simpa [hψ, sub_eq_zero, Function.comp_def] using h1
  have hcross := bw_cross hα hkeyz (fun i _ ↦ hkey i) (by
    have h1 : ((bwE vt).map ψ).natDegree ≤ a :=
      (natDegree_map_le).trans (natDegree_bwE_le vt)
    have h2 : ((bwN vt).map ψ).natDegree ≤ a + k - 1 :=
      (natDegree_map_le).trans (natDegree_bwN_le vt)
    have h3 : (univ \ H).card = n - H.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [h3]
    refine (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_mul_le.trans_lt ?_)
      (natDegree_mul_le.trans_lt ?_)) <;> omega)
  rw [hQ] at hcross
  have hNz : (bwN vt).map ψ = (bwE vt).map ψ * p := by
    apply mul_left_cancel₀ hmon.ne_zero
    rw [← hcross]
    ring
  have hid : (p.map C).map ψ = p := by
    rw [Polynomial.map_map]
    have : ψ.comp C = RingHom.id F := RingHom.ext fun x ↦ by simp [hψ]
    rw [this, Polynomial.map_id]
  rw [Polynomial.map_sub, Polynomial.map_mul, hid, hNz, sub_self]

-- Unique-decoding regime: more than `(l - 1) n` good scalars give correlated agreement.
private theorem ca_unique [DecidableEq F] {n k l e : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hk : 1 ≤ k) (h2e : 2 * e + k ≤ n) (u : Fin l → Fin n → F) (T : Finset F)
    (hT : (l - 1) * n < T.card)
    (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ S : Finset (Fin n), n - e ≤ S.card ∧
      ∃ c : Fin l → Fin n → F, (∀ r, c r ∈ code α k) ∧ ∀ r, ∀ i ∈ S, u r i = c r i := by
  classical
  set φ := algebraMap F[X] (RatFunc F) with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  set βK : Fin n → RatFunc F := fun i ↦ φ (C (α i)) with hβK
  set wK : Fin n → RatFunc F := fun i ↦ φ (wZ u i) with hwK
  have hβinj : Function.Injective βK := fun i j h ↦ hα (C_injective (hφinj h))
  have hT1 : (l - 1) * (e + 1) < T.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hT
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_bw_sol_ratFunc hk u T hT1 hgood
  have hex : ∃ a, BWGood βK wK k e a := ⟨e, ∅, by simp, v₁, hv₁0, fun i _ ↦ congr_fun hv₁ i⟩
  set a := Nat.find hex with ha
  obtain ⟨H, hHa, v, hv0, hv⟩ := Nat.find_spec hex
  have hmin : ∀ b < a, ¬ BWGood βK wK k e b := fun b hb ↦ Nat.find_min hex hb
  obtain ⟨hE0, -, hcop, hdeg⟩ := bw_min_props hβinj hk h2e hmin hHa hv0 hv
  have hkey : ∀ i ∉ H, (bwN v).eval (βK i) = wK i * (bwE v).eval (βK i) := fun i hi ↦ by
    have := hv i hi
    rw [bwMat_mulVec] at this
    exact sub_eq_zero.mp this
  have hcardS : (univ \ H).card = n - H.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- budget zero: the words are interpolated over `F(Z)`
    have hEdeg : (bwE v).natDegree = 0 := by have := natDegree_bwE_le v; omega
    set ε := (bwE v).coeff 0 with hε
    have hEC : bwE v = C ε := eq_C_of_natDegree_eq_zero hEdeg
    have hε0 : ε ≠ 0 := fun h ↦ hE0 (by rw [hEC, h, C_0])
    have hHe : H.card ≤ e := by omega
    obtain ⟨c, hc, hS⟩ := ca_of_interp (k := k) hα u (univ \ H) (by rw [hcardS]; omega)
      (C ε⁻¹ * bwN v)
      ((natDegree_C_mul_le _ _).trans_lt (by have := natDegree_bwN_le v; omega))
      fun i hi ↦ by
        rw [eval_mul, eval_C, hkey i (mem_sdiff.mp hi).2, hEC, eval_C, mul_comm (wK i) ε,
          ← mul_assoc, inv_mul_cancel₀ hε0, one_mul]
    exact ⟨univ \ H, by rw [hcardS]; omega, c, hc, hS⟩
  · -- positive budget: impossible
    exfalso
    obtain ⟨J, hJS, hJk⟩ := exists_subset_card_eq (s := univ \ H) (n := 2 * a + k) (by omega)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    set MR : Matrix (Fin n) (Fin (a + 1) ⊕ Fin (a + k)) F[X] :=
      bwMat (fun i ↦ C (α i)) (wZ u) a k with hMR
    have hMRK : MR.map φ = bwMat βK wK a k := by rw [hMR, bwMat_map]
    set δ : Fin (a + 1) ⊕ Fin (a + k) → ℕ := Sum.elim (fun _ ↦ l - 1) (fun _ ↦ 0) with hδ
    have hδb : ∀ i j, (MR i j).natDegree ≤ δ j := fun i j ↦ by
      rcases j with j | j
      · simp only [hMR, bwMat, Matrix.of_apply, Sum.elim_inl, hδ, natDegree_neg]
        refine natDegree_mul_le.trans ?_
        rw [← C_pow, natDegree_C, add_zero]
        exact natDegree_wZ_le u _
      · simp only [hMR, bwMat, Matrix.of_apply, Sum.elim_inr, hδ]
        rw [← C_pow, natDegree_C]
    have hδsum : ∑ j, δ j = (a + 1) * (l - 1) := by
      simp [hδ, Fintype.sum_sum_type]
    obtain ⟨vt, c, hc0, hc, hvtdeg⟩ := exists_poly_kernel MR δ hδb J v j₀ hj₀
      (by simp [hJk]; omega) fun v' hv' ↦ by
        rw [hMRK] at hv'
        exact bw_uniq_on hβinj hk (by omega) hE0 hcop hdeg
          (fun i hi ↦ hv i (mem_sdiff.mp (hJS hi)).2) v' hv'
    -- the polynomial solution solves the key equations off `H`
    have hvt : ∀ i ∉ H, (MR *ᵥ vt) i = 0 := by
      intro i hi
      apply hφinj
      rw [map_zero, RingHom.map_mulVec, hMRK]
      change (bwMat βK wK a k *ᵥ fun j ↦ φ (vt j)) i = 0
      rw [hc, Matrix.mulVec_smul, Pi.smul_apply, hv i hi, smul_zero]
    set Et := bwE vt with hEt
    set Nt := bwN vt with hNt
    have hEtK : Et.map φ = C c * bwE v := by rw [hEt, bwE_map, hc, bwE_smul]
    have hNtK : Nt.map φ = C c * bwN v := by rw [hNt, bwN_map, hc, bwN_smul]
    have hres : resultant Et Nt a (a + k - 1) ≠ 0 := by
      intro h0
      have h1 := congr_arg φ h0
      rw [map_zero, ← resultant_map_map, hEtK, hNtK, resultant_C_mul_left,
        resultant_C_mul_right] at h1
      exact mul_ne_zero (pow_ne_zero _ hc0) (mul_ne_zero (pow_ne_zero _ hc0)
        (resultant_ne_zero_of_budget hk hE0 (natDegree_bwE_le v) (natDegree_bwN_le v) hcop
          hdeg)) h1
    have hEc : ∀ m, (Et.coeff m).natDegree ≤ (l - 1) * a := by
      intro m
      by_cases hm : m < a + 1
      · have h1 := coeff_bwE vt ⟨m, hm⟩
        have h2 := hvtdeg (Sum.inl ⟨m, hm⟩)
        simp only [hδ, Sum.elim_inl] at h2
        rw [hδsum] at h2
        change (Et.coeff m).natDegree ≤ _
        rw [hEt, h1]
        nlinarith
      · rw [coeff_eq_zero_of_natDegree_lt
          (by have : Et.natDegree ≤ a := natDegree_bwE_le vt; omega)]
        simp
    have hNc : ∀ m, (Nt.coeff m).natDegree ≤ (l - 1) * (a + 1) := by
      intro m
      by_cases hm : m < a + k
      · have h1 := coeff_bwN vt ⟨m, hm⟩
        have h2 := hvtdeg (Sum.inr ⟨m, hm⟩)
        simp only [hδ, Sum.elim_inr] at h2
        rw [hδsum] at h2
        rw [hNt, h1]
        nlinarith
      · rw [coeff_eq_zero_of_natDegree_lt
          (by have : Nt.natDegree ≤ a + k - 1 := natDegree_bwN_le vt; omega)]
        simp
    have hcard := card_le_of_res ha0 hk Et Nt (natDegree_bwE_le vt) hEc hNc hres T
      fun z hz ↦ spec_eq hα hk h2e u hHa vt hvt (hgood z hz)
    have : (l - 1) * (2 * a + k) ≤ (l - 1) * n := Nat.mul_le_mul_left _ (by omega)
    omega

end Unique

section DegPred

open Polynomial

-- Degree-like predicates: `P d x` reads "`x` has degree at most `d`".
private structure DegPred {A : Type*} [CommRing A] (P : ℕ → A → Prop) : Prop where
  zero : ∀ d, P d 0
  one : P 0 1
  mono : ∀ {d d' x}, P d x → d ≤ d' → P d' x
  add : ∀ {d x y}, P d x → P d y → P d (x + y)
  neg : ∀ {d x}, P d x → P d (-x)
  mul : ∀ {d e x y}, P d x → P e y → P (d + e) (x * y)

variable {A : Type*} [CommRing A] {P : ℕ → A → Prop}

private theorem DegPred.sum (hP : DegPred P) {ι : Type*} (t : Finset ι) {d : ℕ} (f : ι → A)
    (hf : ∀ x ∈ t, P d (f x)) : P d (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hP.zero d
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact hP.add (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private theorem DegPred.pow (hP : DegPred P) {d : ℕ} {x : A} (hx : P d x) (n : ℕ) :
    P (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using hP.one
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hP.mul ih hx

private theorem DegPred.sub (hP : DegPred P) {d : ℕ} {x y : A} (hx : P d x) (hy : P d y) :
    P d (x - y) := by
  rw [sub_eq_add_neg]; exact hP.add hx (hP.neg hy)

-- The natural degree of polynomials is degree-like.
private theorem degPred_natDegree {R : Type*} [CommRing R] :
    DegPred (fun d (p : R[X]) ↦ p.natDegree ≤ d) where
  zero d := by simp
  one := by simp
  mono h hd := h.trans hd
  add hx hy := (natDegree_add_le _ _).trans (max_le hx hy)
  neg hx := by rwa [natDegree_neg]
  mul hx hy := natDegree_mul_le.trans (Nat.add_le_add hx hy)

-- The same bound for all coefficients of a polynomial over `A`.
private def PCoeff (P : ℕ → A → Prop) (d : ℕ) (p : A[X]) : Prop := ∀ i, P d (p.coeff i)

private theorem degPred_pCoeff (hP : DegPred P) : DegPred (PCoeff P) where
  zero d i := by simpa using hP.zero d
  one i := by rw [coeff_one]; split_ifs; exacts [hP.one, hP.zero 0]
  mono h hd i := hP.mono (h i) hd
  add hx hy i := by rw [coeff_add]; exact hP.add (hx i) (hy i)
  neg hx i := by rw [coeff_neg]; exact hP.neg (hx i)
  mul hx hy i := by
    rw [coeff_mul]
    exact hP.sum _ _ fun x _ ↦ hP.mul (hx _) (hy _)

private theorem pcoeff_C (hP : DegPred P) {d : ℕ} {a : A} (ha : P d a) : PCoeff P d (C a) := by
  intro i; rw [coeff_C]; split_ifs; exacts [ha, hP.zero d]

private theorem pcoeff_X (hP : DegPred P) : PCoeff P 0 (X : A[X]) := by
  intro i; rw [coeff_X]; split_ifs; exacts [hP.one, hP.zero 0]

private theorem pcoeff_taylor (hP : DegPred P) {d : ℕ} {p : A[X]} (hp : PCoeff P d p) {a : A}
    (ha : P 0 a) : PCoeff P d (Polynomial.taylor a p) := by
  have hQ := degPred_pCoeff hP
  rw [taylor_apply, comp_eq_sum_left]
  refine hQ.sum _ _ fun i _ ↦ ?_
  have h1 : PCoeff P d (C (p.coeff i)) := pcoeff_C hP (hp i)
  have h2 : PCoeff P (i * 0) ((X + C a) ^ i) := hQ.pow (hQ.add (pcoeff_X hP) (pcoeff_C hP ha)) i
  simpa using hQ.mul h1 h2

-- Translation `G(X, Y) ↦ G(X + a, Y + b)` over any commutative ring.
private noncomputable def shiftR (a b : A) : A[X][X] →+* A[X][X] :=
  ((mapAlgHom (taylorAlgHom a)).toRingHom).comp ((taylorAlgHom (C b)).toRingHom)

private theorem shiftR_C (a b : A) (p : A[X]) : shiftR a b (C p) = C (Polynomial.taylor a p) := by
  simp [shiftR]

private theorem shiftR_X (a b : A) : shiftR a b (X : A[X][X]) = X + C (C b) := by
  simp [shiftR]

-- Coefficient bounds for a translate, with `deg b ≤ L` and `deg_Y Q ≤ B`.
private theorem pcoeff_shiftR (hP : DegPred P) {d L B : ℕ} {Q : A[X][X]}
    (hQ : ∀ j, PCoeff P d (Q.coeff j)) (hQB : Q.natDegree ≤ B) {a b : A} (ha : P 0 a)
    (hb : P L b) : ∀ j, PCoeff P (d + L * B) ((shiftR a b Q).coeff j) := by
  have hQ1 := degPred_pCoeff hP
  have hQ2 := degPred_pCoeff hQ1
  have hs : PCoeff (PCoeff P) (d + L * B) (shiftR a b Q) := by
    rw [Q.as_sum_range' (B + 1) (by omega), map_sum]
    refine hQ2.sum _ _ fun j hj ↦ ?_
    have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, shiftR_C, shiftR_X]
    have h3 : PCoeff (PCoeff P) d (C (Polynomial.taylor a (Q.coeff j))) :=
      pcoeff_C hQ1 (pcoeff_taylor hP (hQ j) ha)
    have h4 : PCoeff (PCoeff P) L (X + C (C b)) :=
      hQ2.add (hQ2.mono (pcoeff_X hQ1) (Nat.zero_le L)) (pcoeff_C hQ1 (pcoeff_C hP hb))
    refine hQ2.mono (hQ2.mul h3 (hQ2.pow h4 j)) ?_
    have : j * L ≤ L * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hjB
    omega
  exact hs

end DegPred

section Hensel

open Polynomial

variable {A : Type*} [CommRing A]

-- Truncations of the root `W` of `W + Ψ(X, W) = 0` with `W(0) = 0`, one coefficient at a time.
private noncomputable def henselT (Ψ : A[X][X]) : ℕ → A[X]
  | 0 => 0
  | s + 1 => henselT Ψ s + C (-((Ψ.eval (henselT Ψ s)).coeff (s + 1))) * X ^ (s + 1)

private theorem henselT_natDegree_le (Ψ : A[X][X]) (s : ℕ) : (henselT Ψ s).natDegree ≤ s := by
  induction s with
  | zero => simp [henselT]
  | succ s ih =>
    rw [henselT]
    refine (natDegree_add_le _ _).trans (max_le (ih.trans (Nat.le_succ s)) ?_)
    exact (natDegree_C_mul_X_pow_le _ _)

private theorem henselT_coeff_succ_of_le (Ψ : A[X][X]) {s j : ℕ} (hj : j ≤ s) :
    (henselT Ψ (s + 1)).coeff j = (henselT Ψ s).coeff j := by
  rw [henselT, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]

private theorem henselT_coeff_of_le (Ψ : A[X][X]) {s s' j : ℕ} (hj : j ≤ s) (hs : s ≤ s') :
    (henselT Ψ s').coeff j = (henselT Ψ s).coeff j := by
  induction s', hs using Nat.le_induction with
  | base => rfl
  | succ s' hs ih => rw [henselT_coeff_succ_of_le Ψ (hj.trans hs), ih]

private theorem henselT_coeff_zero (Ψ : A[X][X]) (s : ℕ) : (henselT Ψ s).coeff 0 = 0 := by
  rw [henselT_coeff_of_le Ψ (Nat.zero_le 0) (Nat.zero_le s)]
  simp [henselT]

private theorem henselT_coeff_self (Ψ : A[X][X]) (s : ℕ) :
    (henselT Ψ (s + 1)).coeff (s + 1) = -((Ψ.eval (henselT Ψ s)).coeff (s + 1)) := by
  rw [henselT, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (henselT_natDegree_le Ψ s) (Nat.lt_succ_self s)),
    zero_add]

private theorem eval_map_mapRingHom {B : Type*} [CommRing B] (φ : A →+* B) (Ψ : A[X][X])
    (p : A[X]) : (Ψ.map (mapRingHom φ)).eval (p.map φ) = (Ψ.eval p).map φ := by
  rw [eval_map, ← coe_mapRingHom, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

-- The recursion commutes with ring homomorphisms.
private theorem henselT_map {B : Type*} [CommRing B] (φ : A →+* B) (Ψ : A[X][X]) (s : ℕ) :
    henselT (Ψ.map (mapRingHom φ)) s = (henselT Ψ s).map φ := by
  induction s with
  | zero => simp [henselT]
  | succ s ih =>
    rw [henselT, henselT, ih, eval_map_mapRingHom]
    simp [coeff_map]

-- Only the coefficients of `W` below `s + 1` matter for the coefficient `s + 1` of `Ψ(X, W)`.
private theorem coeff_eval_congr (Ψ : A[X][X])
    (hΨ1 : (Ψ.coeff 1).coeff 0 = 0) {U V : A[X]} (hU : U.coeff 0 = 0) (hV : V.coeff 0 = 0)
    {s : ℕ} (hUV : ∀ j ≤ s, U.coeff j = V.coeff j) :
    (Ψ.eval U).coeff (s + 1) = (Ψ.eval V).coeff (s + 1) := by
  have hXU : X ∣ U := X_dvd_iff.mpr hU
  have hXV : X ∣ V := X_dvd_iff.mpr hV
  have hd : X ^ (s + 1) ∣ U - V := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hUV d (by omega), sub_self]
  have key : X ^ (s + 2) ∣ Ψ.eval U - Ψ.eval V := by
    rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun b _ ↦ ?_
    rw [← mul_sub]
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · simp
      · rw [pow_one, pow_one, show s + 2 = 1 + (s + 1) by ring, pow_add, pow_one]
        exact mul_dvd_mul (X_dvd_iff.mpr hΨ1) hd
    · refine Dvd.dvd.mul_left ?_ _
      rw [← Commute.geom_sum₂_mul (Commute.all U V), mul_comm,
        show s + 2 = (s + 1) + 1 by ring, pow_succ]
      refine mul_dvd_mul hd (Finset.dvd_sum fun i hi ↦ ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [pow_zero, one_mul]
        exact dvd_pow hXV (by have := Finset.mem_range.mp hi; omega)
      · exact (dvd_pow hXU hi0.ne').mul_right _
  have := (X_pow_dvd_iff.mp key) (s + 1) (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

-- Uniqueness: a root `W` with `W(0) = 0` has the coefficients produced by the recursion.
private theorem coeff_eq_henselT (Ψ : A[X][X])
    (hΨ1 : (Ψ.coeff 1).coeff 0 = 0) {W : A[X]} (hW0 : W.coeff 0 = 0)
    (hW : W + Ψ.eval W = 0) : ∀ s, ∀ j ≤ s, W.coeff j = (henselT Ψ s).coeff j := by
  intro s
  induction s with
  | zero =>
    intro j hj
    rw [Nat.le_zero.mp hj, hW0, henselT_coeff_zero]
  | succ s ih =>
    intro j hj
    rcases Nat.lt_or_ge j (s + 1) with hjs | hjs
    · rw [ih j (by omega), henselT_coeff_succ_of_le Ψ (by omega)]
    · have hj' : j = s + 1 := by omega
      subst hj'
      have h1 := congr_arg (fun p ↦ p.coeff (s + 1)) hW
      simp only [coeff_add, coeff_zero] at h1
      rw [henselT_coeff_self, ← coeff_eval_congr Ψ hΨ1 hW0 (henselT_coeff_zero Ψ s) ih]
      exact eq_neg_of_add_eq_zero_left h1

-- The coefficient `s` of the root, produced by the recursion.
private noncomputable def hensel (Ψ : A[X][X]) (s : ℕ) : A := (henselT Ψ s).coeff s

-- Degree bounds for the recursion, for any degree-like predicate `P`.
private theorem henselT_bound {P : ℕ → A → Prop} (hP : DegPred P)
    (γ : ℕ) (Ψ : A[X][X]) (hΨ0 : (Ψ.coeff 0).coeff 0 = 0)
    (hΨ : ∀ a b, P ((2 * a + b - 1) * γ) ((Ψ.coeff b).coeff a)) (s : ℕ) :
    ∀ i, P ((2 * i - 1) * γ) ((henselT Ψ s).coeff i) := by
  have P0 := hP.zero
  have P1 := hP.one
  have Pmono : ∀ {d d' x}, P d x → d ≤ d' → P d' x := hP.mono
  have Pneg : ∀ {d x}, P d x → P d (-x) := hP.neg
  have Pmul : ∀ {d e x y}, P d x → P e y → P (d + e) (x * y) := hP.mul
  -- the invariant for products of `u` copies of a root truncation
  let HB : ℕ → A[X] → Prop := fun u W ↦
    ∀ i, (i < u → W.coeff i = 0) ∧ P (2 * i * γ - u * γ) (W.coeff i)
  have HBmul : ∀ {u v U V}, HB u U → HB v V → HB (u + v) (U * V) := by
    intro u v U V hU hV i
    rw [coeff_mul]
    refine ⟨fun hi ↦ Finset.sum_eq_zero fun x hx ↦ ?_, hP.sum _ _ fun x hx ↦ ?_⟩
    · rw [Finset.mem_antidiagonal] at hx
      rcases Nat.lt_or_ge x.1 u with h | h
      · rw [(hU x.1).1 h, zero_mul]
      · rw [(hV x.2).1 (by omega), mul_zero]
    · rw [Finset.mem_antidiagonal] at hx
      rcases Nat.lt_or_ge x.1 u with h | h
      · rw [(hU x.1).1 h, zero_mul]; exact P0 _
      rcases Nat.lt_or_ge x.2 v with h' | h'
      · rw [(hV x.2).1 h', mul_zero]; exact P0 _
      refine Pmono (Pmul (hU x.1).2 (hV x.2).2) ?_
      rw [← hx]
      have h1 : u * γ ≤ 2 * x.1 * γ := Nat.mul_le_mul_right _ (by omega)
      have h2 : v * γ ≤ 2 * x.2 * γ := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * (x.1 + x.2) * γ = 2 * x.1 * γ + 2 * x.2 * γ := by ring
      have h4 : (u + v) * γ = u * γ + v * γ := by ring
      omega
  have HBone : HB 0 1 := fun i ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), by
    rw [coeff_one]; split_ifs with h
    · subst h; simpa using P1
    · exact P0 _⟩
  have HBpow : ∀ {W} (b : ℕ), HB 1 W → HB b (W ^ b) := by
    intro W b hW
    induction b with
    | zero => simpa using HBone
    | succ b ih => rw [pow_succ]; exact HBmul ih hW
  induction s with
  | zero => intro i; simp only [henselT, coeff_zero]; exact P0 _
  | succ s ih =>
    have hW : HB 1 (henselT Ψ s) := fun i ↦ ⟨fun hi ↦ by
      rw [Nat.lt_one_iff.mp hi, henselT_coeff_zero], by
      have := ih i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [henselT_coeff_zero]; exact P0 _
      · refine Pmono this (le_of_eq ?_)
        have : (2 * i - 1) * γ = 2 * i * γ - γ := by rw [Nat.sub_mul, one_mul]
        rw [this, one_mul]⟩
    intro i
    rcases Nat.lt_or_ge i (s + 1) with hi | hi
    · rw [henselT_coeff_succ_of_le Ψ (by omega)]; exact ih i
    rcases Nat.lt_or_ge (s + 1) i with hi' | hi'
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (henselT_natDegree_le Ψ _) hi')]
      exact P0 _
    have hi2 : i = s + 1 := by omega
    subst hi2
    rw [henselT_coeff_self]
    refine Pneg ?_
    rw [eval_eq_sum, sum_def, finsetSum_coeff]
    refine hP.sum _ _ fun b _ ↦ ?_
    rw [coeff_mul]
    refine hP.sum _ _ fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hp := HBpow b hW x.2
    by_cases h00 : x.1 = 0 ∧ b = 0
    · rw [h00.1, h00.2, hΨ0, zero_mul]; exact P0 _
    rcases Nat.lt_or_ge x.2 b with h | h
    · rw [hp.1 h, mul_zero]; exact P0 _
    refine Pmono (Pmul (hΨ x.1 b) hp.2) (le_of_eq ?_)
    have h1 : 1 ≤ 2 * x.1 + b := by omega
    have e1 : (2 * x.1 + b - 1) * γ + (2 * x.2 * γ - b * γ) = (2 * (s + 1) - 1) * γ := by
      have h2 : b * γ ≤ 2 * x.2 * γ := Nat.mul_le_mul_right _ (by omega)
      zify [h1, h2, (by omega : 1 ≤ 2 * (s + 1))]
      have hx' : (x.1 : ℤ) + x.2 = s + 1 := by exact_mod_cast hx
      linear_combination (2 * (γ : ℤ)) * hx'
    exact e1

end Hensel

section Johnson

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F]

-- Specialization `Z ↦ z` of `F[Z][X][Y]`.
private noncomputable def specZ (z : F) : F[X][X][X] →+* F[X][X] :=
  mapRingHom (mapRingHom (evalRingHom z))

private theorem specZ_shiftR (a b : F[X]) (z : F) (Q : F[X][X][X]) :
    specZ z (shiftR a b Q) = shift (a.eval z) (b.eval z) (specZ z Q) := by
  have : (specZ z).comp (shiftR a b) = (shift (a.eval z) (b.eval z)).toRingHom.comp (specZ z) := by
    refine ringHom_ext (fun p ↦ ?_) ?_
    · simp [specZ, shiftR, shift]
    · simp [specZ, shiftR, shift]
  exact congrArg (fun f : F[X][X][X] →+* F[X][X] ↦ f Q) this

private theorem coeff_specZ (z : F) (Q : F[X][X][X]) (i j : ℕ) :
    ((specZ z Q).coeff j).coeff i = ((Q.coeff j).coeff i).eval z := by
  simp [specZ, coeff_map]

-- Multiplicity conditions over `F[Z]` survive specialization.
private theorem hasRootMult_specZ {Q : F[X][X][X]} {a b : F[X]} {r : ℕ} (z : F)
    (hQ : ∀ i j, i + j < r → ((shiftR a b Q).coeff j).coeff i = 0) :
    HasRootMult (specZ z Q) (a.eval z) (b.eval z) r := by
  apply hasRootMult_of_coeff
  intro i j hij
  rw [← specZ_shiftR, coeff_specZ, hQ i j hij, eval_zero]

-- At a scalar where a polynomial of degree `< k` agrees often enough with the curve point,
-- `Y - P(X)` divides the specialized interpolant.
private theorem X_sub_C_dvd_specZ [DecidableEq F] {n k l D r : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (u : Fin l → Fin n → F) {Q : F[X][X][X]}
    (hQw : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i + (k - 1) * j ≤ D)
    (hQm : ∀ p, ∀ i j, i + j < r → ((shiftR (C (α p)) (wZ u p) Q).coeff j).coeff i = 0)
    (z : F) {P : F[X]} (hP : P.natDegree ≤ k - 1)
    (hagree : D < #{i | P.eval (α i) = (wZ u i).eval z} * r) :
    X - C P ∣ specZ z Q := by
  refine X_sub_C_dvd_of_agree hα (y := fun i ↦ (wZ u i).eval z) (fun j i h ↦ ?_)
    (fun p ↦ ?_) hP hagree
  · rw [coeff_specZ] at h
    exact hQw j i fun h0 ↦ h (by rw [h0, eval_zero])
  · have := hasRootMult_specZ z (hQm p)
    rwa [eval_C] at this

-- Bezout-type count: scalars `z` at which two polynomials in `T` over `F[Z]` share a root.
private theorem card_common_root_le (Rp Ap : F[X][X]) (m q DR DA : ℕ) (hm : m ≠ 0 ∨ q ≠ 0)
    (hRm : Rp.natDegree ≤ m) (hAq : Ap.natDegree ≤ q)
    (hR : ∀ i, (Rp.coeff i).natDegree ≤ DR) (hA : ∀ i, (Ap.coeff i).natDegree ≤ DA)
    (hres : resultant Rp Ap m q ≠ 0) (S : Finset F)
    (hS : ∀ z ∈ S, ∃ t : F, (Rp.map (evalRingHom z)).eval t = 0 ∧
      (Ap.map (evalRingHom z)).eval t = 0) :
    S.card ≤ m * DA + q * DR := by
  classical
  have hroot : ∀ z ∈ S, (resultant Rp Ap m q).eval z = 0 := by
    intro z hz
    obtain ⟨t, ht1, ht2⟩ := hS z hz
    have h1 : (evalRingHom z) (resultant Rp Ap m q) =
        resultant (Rp.map (evalRingHom z)) (Ap.map (evalRingHom z)) m q :=
      (resultant_map_map _ _ _ _ _).symm
    obtain ⟨p, p', -, -, hpp⟩ := exists_mul_add_mul_eq_C_resultant
      (Rp.map (evalRingHom z)) (Ap.map (evalRingHom z)) ((natDegree_map_le).trans hRm)
      ((natDegree_map_le).trans hAq) hm
    have h2 := congr_arg (fun f ↦ f.eval t) hpp
    simp only [eval_add, eval_mul, ht1, ht2, zero_mul, add_zero, eval_C] at h2
    rw [coe_evalRingHom] at h1
    rw [h1, ← h2]
  have h1 := natDegree_resultant_le Rp Ap m q DR DA hR hA
  have h2 : S.card ≤ (resultant Rp Ap m q).natDegree := by
    by_contra hlt
    push Not at hlt
    exact hres (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S hroot hlt)
  omega

-- Polynomials over `F[Z]` all of whose coefficients have `Z`-degree at most `d`.
private def CDeg (d : ℕ) (p : F[X][X]) : Prop := ∀ i, (p.coeff i).natDegree ≤ d

private theorem CDeg.mono {d d' : ℕ} {p : F[X][X]} (h : CDeg d p) (hd : d ≤ d') : CDeg d' p :=
  fun i ↦ (h i).trans hd

private theorem CDeg.add {d : ℕ} {p q : F[X][X]} (hp : CDeg d p) (hq : CDeg d q) :
    CDeg d (p + q) := fun i ↦ by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hp i) (hq i))

private theorem CDeg.sum {ι : Type*} (s : Finset ι) {d : ℕ} {p : ι → F[X][X]}
    (h : ∀ x ∈ s, CDeg d (p x)) : CDeg d (∑ x ∈ s, p x) := fun i ↦ by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx ↦ h x hx i

private theorem CDeg.mul {d e : ℕ} {p q : F[X][X]} (hp : CDeg d p) (hq : CDeg e q) :
    CDeg (d + e) (p * q) := fun i ↦ by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ ↦
    natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

private theorem CDeg.C {d : ℕ} {c : F[X]} (hc : c.natDegree ≤ d) : CDeg d (Polynomial.C c) :=
    fun i ↦ by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

private theorem CDeg.X : CDeg 0 (Polynomial.X : F[X][X]) := fun i ↦ by
  rw [coeff_X]
  split_ifs <;> simp

private theorem CDeg.pow {d : ℕ} {p : F[X][X]} (hp : CDeg d p) (j : ℕ) : CDeg (j * d) (p ^ j) := by
  induction j with
  | zero => simpa using CDeg.C (c := 1) (by simp)
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hp

-- The same bound one level up, for polynomials in `Y` over `F[Z][X]`.
private def CDeg2 (d : ℕ) (Q : F[X][X][X]) : Prop := ∀ j, CDeg d (Q.coeff j)

private theorem CDeg2.mono {d d' : ℕ} {Q : F[X][X][X]} (h : CDeg2 d Q) (hd : d ≤ d') :
    CDeg2 d' Q := fun j ↦ (h j).mono hd

private theorem CDeg2.add {d : ℕ} {P Q : F[X][X][X]} (hP : CDeg2 d P) (hQ : CDeg2 d Q) :
    CDeg2 d (P + Q) := fun j ↦ by rw [coeff_add]; exact (hP j).add (hQ j)

private theorem CDeg2.sum {ι : Type*} (s : Finset ι) {d : ℕ} {P : ι → F[X][X][X]}
    (h : ∀ x ∈ s, CDeg2 d (P x)) : CDeg2 d (∑ x ∈ s, P x) := fun j ↦ by
  rw [finsetSum_coeff]
  exact CDeg.sum _ fun x hx ↦ h x hx j

private theorem CDeg2.mul {d e : ℕ} {P Q : F[X][X][X]} (hP : CDeg2 d P) (hQ : CDeg2 e Q) :
    CDeg2 (d + e) (P * Q) := fun j ↦ by
  rw [coeff_mul]
  exact CDeg.sum _ fun x _ ↦ (hP _).mul (hQ _)

private theorem CDeg2.C {d : ℕ} {p : F[X][X]} (hp : CDeg d p) : CDeg2 d (Polynomial.C p) :=
    fun j ↦ by
  rw [coeff_C]
  split_ifs
  · exact hp
  · exact fun i ↦ by simp

private theorem CDeg2.X : CDeg2 0 (Polynomial.X : F[X][X][X]) := fun j ↦ by
  rw [coeff_X]
  split_ifs
  · exact CDeg.C (by simp)
  · exact fun i ↦ by simp

private theorem CDeg2.pow {d : ℕ} {P : F[X][X][X]} (hP : CDeg2 d P) (j : ℕ) :
    CDeg2 (j * d) (P ^ j) := by
  induction j with
  | zero => simpa using CDeg2.C (CDeg.C (c := 1) (d := 0) (by simp))
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

-- Translating `X` by a constant keeps the coefficient bound.
private theorem CDeg.taylor {d : ℕ} {p : F[X][X]} (hp : CDeg d p) (a : F) :
    CDeg d (Polynomial.taylor (Polynomial.C a) p) := by
  rw [taylor_apply, comp_eq_sum_left]
  refine CDeg.sum _ fun i _ ↦ ?_
  have h1 : CDeg d (Polynomial.C (p.coeff i)) := CDeg.C (hp i)
  have h2 : CDeg (i * 0) ((Polynomial.X + Polynomial.C (Polynomial.C a)) ^ i) :=
    (CDeg.X.add (CDeg.C (by simp))).pow i
  simpa using h1.mul h2

-- Coefficient bound for a translate `Q(X + a, Y + b)` with `a ∈ F`, `deg b ≤ L`, `deg_Y Q ≤ B`.
private theorem cdeg2_shiftR {DZ L B : ℕ} {Q : F[X][X][X]} (hQ : CDeg2 DZ Q)
    (hQB : Q.natDegree ≤ B) (a : F) {b : F[X]} (hb : b.natDegree ≤ L) :
    CDeg2 (DZ + L * B) (shiftR (C a) b Q) := by
  have hQs := Q.as_sum_range' (B + 1) (by omega)
  rw [hQs]
  rw [map_sum]
  refine CDeg2.sum _ fun j hj ↦ ?_
  have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have h1 : shiftR (C a) b (Polynomial.C (Q.coeff j)) =
      Polynomial.C (taylor (C a) (Q.coeff j)) := by
    simp [shiftR]
  have h2 : shiftR (C a) b (X : F[X][X][X]) = X + Polynomial.C (Polynomial.C b) := by
    simp [shiftR]
  rw [h1, h2]
  have h3 : CDeg2 DZ (Polynomial.C (taylor (C a) (Q.coeff j))) := CDeg2.C ((hQ j).taylor a)
  have h4 : CDeg2 (j * L) ((X + Polynomial.C (Polynomial.C b)) ^ j) :=
    ((CDeg2.X.mono (Nat.zero_le L)).add (CDeg2.C (CDeg.C hb))).pow j
  refine (h3.mul h4).mono ?_
  have : j * L ≤ L * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hjB
  omega

private theorem shiftR_smul (a b : F[X]) (c : F) (Q : F[X][X][X]) :
    shiftR a b (c • Q) = c • shiftR a b Q := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  simp [shiftR, Polynomial.algebraMap_apply]

-- `shiftR` as an `F`-linear map.
private noncomputable def shiftRL (a b : F[X]) : F[X][X][X] →ₗ[F] F[X][X][X] where
  toFun := shiftR a b
  map_add' := map_add _
  map_smul' := shiftR_smul a b

-- The nested monomial `Y^j X^i Z^s`.
private noncomputable def mono3 (i j s : ℕ) : F[X][X][X] := monomial j (monomial i (monomial s 1))

private theorem coeff_mono3 (i j s i' j' s' : ℕ) :
    (((mono3 (F := F) i j s).coeff j').coeff i').coeff s' =
      if i' = i ∧ j' = j ∧ s' = s then 1 else 0 := by
  simp only [mono3, coeff_monomial]
  by_cases hj : j = j' <;> by_cases hi : i = i' <;> by_cases hs : s = s' <;>
    simp [hj, hi, hs, eq_comm]

-- Guruswami–Sudan interpolation over `F[Z]` with a `Z`-degree bound, by counting over `F`.
private theorem exists_interpolant_Z {n l : ℕ} (α : Fin n → F) (u : Fin l → Fin n → F)
    (w B D r DZ : ℕ)
    (hcount : n * (r * (r + 1) / 2) * (DZ + (l - 1) * B + 1) <
      ((range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + w * ij.2 ≤ D).card *
        (DZ + 1)) :
    ∃ Q : F[X][X][X], Q ≠ 0 ∧ Q.natDegree ≤ B ∧ CDeg2 DZ Q ∧
      (∀ j i, (Q.coeff j).coeff i ≠ 0 → i + w * j ≤ D) ∧
      ∀ p, ∀ i j, i + j < r → ((shiftR (C (α p)) (wZ u p) Q).coeff j).coeff i = 0 := by
  classical
  set M := (range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + w * ij.2 ≤ D
    with hM
  set ι := M × Fin (DZ + 1)
  let e : (ι → F) →ₗ[F] F[X][X][X] :=
    ∑ m : ι, (LinearMap.proj m).smulRight (mono3 m.1.1.1 m.1.1.2 m.2)
  have he : ∀ c, e c = ∑ m : ι, c m • mono3 m.1.1.1 m.1.1.2 m.2 := by intro c; simp [e]
  have hcoeff : ∀ c (i j s : ℕ), (((e c).coeff j).coeff i).coeff s =
      if h : (i, j) ∈ M ∧ s < DZ + 1 then c (⟨(i, j), h.1⟩, ⟨s, h.2⟩) else 0 := by
    intro c i j s
    rw [he]
    simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_mono3]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨⟨(i, j), h.1⟩, ⟨s, h.2⟩⟩ : ι)]
      · simp
      · rintro ⟨⟨⟨i', j'⟩, hm⟩, ⟨s', hs'⟩⟩ _ hne
        rw [ite_eq_right fun h' ↦ hne (by
          obtain ⟨rfl, rfl, rfl⟩ := h'
          rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun ⟨⟨⟨i', j'⟩, hm⟩, ⟨s', hs'⟩⟩ _ ↦ ?_
      rw [ite_eq_right fun h' ↦ h (by
        obtain ⟨rfl, rfl, rfl⟩ := h'
        exact ⟨hm, hs'⟩), mul_zero]
  -- constraints
  set KZ := DZ + (l - 1) * B + 1 with hKZ
  let Lc : F[X][X][X] →ₗ[F] (Fin n × lowMonomials r × Fin KZ → F) :=
    LinearMap.pi fun p ↦ (lcoeff F p.2.2) ∘ₗ ((lcoeff F[X] p.2.1.1.2.1).restrictScalars F) ∘ₗ
      ((lcoeff F[X][X] p.2.1.1.2.2).restrictScalars F) ∘ₗ
        (shiftRL (C (α p.1)) (wZ u p.1))
  have hfin : Module.finrank F (Fin n × lowMonomials r × Fin KZ → F) <
      Module.finrank F (ι → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, card_lowMonomials, ι]
    rw [← mul_assoc]
    exact hcount
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Lc ∘ₗ e) hfin)
  set Q := e c with hQ
  have hQne : Q ≠ 0 := by
    intro h0
    apply hc0
    funext ⟨m, s⟩
    have := hcoeff c m.1.1 m.1.2 s
    rw [← hQ, h0] at this
    simp only [coeff_zero, Prod.mk.eta, Subtype.coe_eta, Fin.eta] at this
    rw [dite_eq_left ⟨m.2, s.2⟩] at this
    exact this.symm
  have hcoeffQ : ∀ j i, (Q.coeff j).coeff i ≠ 0 → (i, j) ∈ M := by
    intro j i h
    by_contra hm
    apply h
    ext s
    rw [hQ, hcoeff, dite_eq_right fun h' ↦ hm h'.1, coeff_zero]
  have hQB : Q.natDegree ≤ B := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext i s
    rw [coeff_zero, coeff_zero, hQ, hcoeff, dite_eq_right]
    rintro ⟨hm, -⟩
    simp only [hM, mem_filter, mem_product, mem_range] at hm
    have : (j : WithBot ℕ) < B + 1 := by exact_mod_cast hm.1.2
    exact absurd hj (not_lt.mpr (by exact_mod_cast Nat.lt_succ_iff.mp hm.1.2))
  have hQZ : CDeg2 DZ Q := by
    intro j i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro s hs
    rw [hQ, hcoeff, dite_eq_right]
    rintro ⟨-, hs'⟩
    exact absurd hs (not_lt.mpr (by exact_mod_cast Nat.lt_succ_iff.mp hs'))
  refine ⟨Q, hQne, hQB, hQZ, fun j i h ↦ ?_, fun p i j hij ↦ ?_⟩
  · have hm := hcoeffQ j i h
    simp only [hM, mem_filter] at hm
    exact hm.2
  · have hdeg := cdeg2_shiftR hQZ hQB (α p) (natDegree_wZ_le u p) j i
    ext s
    rw [coeff_zero]
    by_cases hs : s < KZ
    · have hmem : (⟨i + j, (i, j)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ lowMonomials r := by
        simp [mem_sigma, mem_antidiagonal, hij]
      have := congrFun (LinearMap.mem_ker.mp hc) (p, ⟨_, hmem⟩, ⟨s, hs⟩)
      simpa [Lc, shiftRL] using this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

-- Double counting: if every scalar of `T` has `t` agreements, few agreements per position
-- outside `I` force `I` to have at least `t` positions.
omit [Field F] in
private theorem card_ge_of_double_count {n : ℕ} (T : Finset F) (A : F → Finset (Fin n))
    (t N : ℕ) (hA : ∀ z ∈ T, t ≤ (A z).card) (I : Finset (Fin n))
    (hI : ∀ i ∉ I, (T.filter fun z ↦ i ∈ A z).card ≤ N) (hT : n * N < T.card) :
    t ≤ I.card := by
  classical
  by_contra hlt
  push Not at hlt
  have h1 : T.card * t ≤ ∑ z ∈ T, (A z).card := by
    have : ∑ _z ∈ T, t = T.card * t := by rw [Finset.sum_const, smul_eq_mul]
    rw [← this]
    exact Finset.sum_le_sum hA
  have h2 : ∑ z ∈ T, (A z).card = ∑ i, (T.filter fun z ↦ i ∈ A z).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [Finset.sum_ite_mem]
  have h3 : ∑ i, (T.filter fun z ↦ i ∈ A z).card ≤ I.card * T.card + n * N := by
    rw [← Finset.sum_add_sum_compl I]
    refine Nat.add_le_add ?_ ?_
    · have : ∑ _i ∈ I, T.card = I.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
      rw [← this]
      exact Finset.sum_le_sum fun i _ ↦ Finset.card_filter_le _ _
    · calc ∑ i ∈ Iᶜ, (T.filter fun z ↦ i ∈ A z).card ≤ ∑ _i ∈ Iᶜ, N :=
            Finset.sum_le_sum fun i hi ↦ hI i (Finset.mem_compl.mp hi)
        _ ≤ n * N := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h4 : T.card * t ≤ I.card * T.card + n * N := by omega
  have h5 : I.card * T.card + T.card ≤ T.card * t := by
    rw [mul_comm I.card, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hlt
  omega

-- Reordering `F[Z][X][Y]` so that `Z` is the outer variable.
private noncomputable def zOuter : F[X][X][X] ≃ₐ[F] F[X][X][X] :=
  (Polynomial.mapAlgEquiv (Bivariate.swap (R := F))).trans
    ((Bivariate.swap (R := F[X])).restrictScalars F)

private theorem zOuter_monomial (j i s : ℕ) (c : F) :
    zOuter (monomial j (monomial i (monomial s c))) = monomial s (monomial j (monomial i c)) := by
  have h1 : (Polynomial.mapAlgEquiv (Bivariate.swap (R := F)))
      (monomial j (monomial i (monomial s c))) = monomial j (monomial s (monomial i c)) := by
    rw [coe_mapAlgEquiv, Polynomial.map_monomial]
    congr 1
    exact Bivariate.swap_monomial_monomial _ _ _
  change (Bivariate.swap (R := F[X])) ((Polynomial.mapAlgEquiv (Bivariate.swap (R := F)))
      (monomial j (monomial i (monomial s c)))) = _
  rw [h1]
  exact Bivariate.swap_monomial_monomial _ _ _

private theorem coeff_zOuter (P : F[X][X][X]) (s j i : ℕ) :
    (((zOuter P).coeff s).coeff j).coeff i = ((P.coeff j).coeff i).coeff s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j' q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial i' c =>
      induction c using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
      | monomial s' c =>
        rw [zOuter_monomial]
        simp only [coeff_monomial]
        by_cases h1 : s' = s <;> by_cases h2 : j' = j <;> by_cases h3 : i' = i <;>
          simp [h1, h2, h3]

-- The `Z`-degree bound passes to divisors.
private theorem cdeg2_of_dvd {d : ℕ} {f Q : F[X][X][X]} (hfQ : f ∣ Q) (hQ0 : Q ≠ 0)
    (hQ : CDeg2 d Q) : CDeg2 d f := by
  have h1 : (zOuter Q).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro s hs
    ext j i
    rw [coeff_zOuter]
    simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQ j i) hs)
  have h2 : (zOuter f).natDegree ≤ d := by
    refine (natDegree_le_of_dvd (map_dvd zOuter hfQ) ?_).trans h1
    exact fun h ↦ hQ0 (zOuter.injective (by rw [h, map_zero]))
  intro j i
  rw [natDegree_le_iff_coeff_eq_zero]
  intro s hs
  rw [← coeff_zOuter, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hs)]
  simp only [coeff_zero]

-- Some irreducible factor of `Q` of positive `Y`-degree carries a share of the scalars
-- proportional to its `Y`-degree.
open Classical in
private theorem exists_factor_many {B : ℕ} {Q : F[X][X][X]} (hQ0 : Q ≠ 0)
    (hQB : Q.natDegree ≤ B) (T : Finset F) (hTne : T.Nonempty) (P : F → F[X])
    (hT : ∀ z ∈ T, specZ z Q ≠ 0 ∧ X - C (P z) ∣ specZ z Q) :
    ∃ H : F[X][X][X], Irreducible H ∧ H ∣ Q ∧ 1 ≤ H.natDegree ∧
      T.card * H.natDegree ≤ B * (T.filter fun z ↦ X - C (P z) ∣ specZ z H).card := by
  classical
  set fs := UniqueFactorizationMonoid.factors Q with hfs
  obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.factors_prod (a := Q) (by exact hQ0)
  have hmem : ∀ f ∈ fs, Irreducible f ∧ f ∣ Q := fun f hf ↦
    ⟨UniqueFactorizationMonoid.irreducible_of_factor f hf,
      UniqueFactorizationMonoid.dvd_of_mem_factors hf⟩
  -- every good scalar is carried by a factor of positive degree
  have hcarry : ∀ z ∈ T, ∃ f ∈ fs, 1 ≤ f.natDegree ∧ X - C (P z) ∣ specZ z f := by
    intro z hz
    obtain ⟨hQz, hdvd⟩ := hT z hz
    have hprime : Prime (X - C (P z)) := prime_X_sub_C (P z)
    have h1 : X - C (P z) ∣ (fs.map (specZ z)).prod := by
      rw [← map_multiset_prod]
      have h2 : specZ z Q = specZ z fs.prod * specZ z (v : F[X][X][X]) := by
        rw [← map_mul, hv]
      rw [h2] at hdvd
      exact (hprime.dvd_or_dvd hdvd).resolve_right fun h ↦
        hprime.not_dvd_one (h.trans (isUnit_iff_dvd_one.mp ((Units.isUnit v).map (specZ z))))
    obtain ⟨f, hf, hfz⟩ := hprime.exists_mem_multiset_map_dvd h1
    refine ⟨f, hf, ?_, hfz⟩
    by_contra hdeg
    push Not at hdeg
    have hf0 : f.natDegree = 0 := by omega
    have hz0 : specZ z f = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hfz ?_
      rw [natDegree_X_sub_C]
      exact lt_of_le_of_lt (natDegree_map_le.trans hf0.le) one_pos
    obtain ⟨c, hc⟩ := (hmem f hf).2
    exact hQz (by rw [hc, map_mul, hz0, zero_mul])
  set S := fs.toFinset.filter fun f ↦ 1 ≤ f.natDegree with hS
  have hsum : ∑ f ∈ S, f.natDegree ≤ B := by
    have h0 : (0 : F[X][X][X]) ∉ fs := fun h ↦ (hmem 0 h).1.ne_zero rfl
    have h1 : (fs.map natDegree).sum = Q.natDegree := by
      rw [← natDegree_multiset_prod fs h0, ← hv, natDegree_mul (Multiset.prod_ne_zero h0)
        (Units.ne_zero v), natDegree_eq_zero_of_isUnit (Units.isUnit v), add_zero]
    have h3 : ∑ f ∈ S, f.natDegree ≤ (fs.map natDegree).sum := by
      calc ∑ f ∈ S, f.natDegree ≤ ∑ f ∈ fs.toFinset, f.natDegree :=
            Finset.sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ (fs.map natDegree).sum := by
          rw [Finset.sum_multiset_map_count]
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have : 1 ≤ fs.count f := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hf)
          rw [smul_eq_mul]
          nlinarith
    omega
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hTne
    obtain ⟨f, hf, hdeg, -⟩ := hcarry z hz
    exact ⟨f, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hf, hdeg⟩⟩
  have hcover : T ⊆ S.biUnion fun f ↦ T.filter fun z ↦ X - C (P z) ∣ specZ z f := by
    intro z hz
    obtain ⟨f, hf, hdeg, hfz⟩ := hcarry z hz
    exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hf, hdeg⟩,
      mem_filter.mpr ⟨hz, hfz⟩⟩
  -- weighted pigeonhole
  by_contra hcon
  push Not at hcon
  have hlt : ∀ f ∈ S, B * (T.filter fun z ↦ X - C (P z) ∣ specZ z f).card <
      T.card * f.natDegree := by
    intro f hf
    have hf' := mem_filter.mp hf
    exact hcon f (hmem f (Multiset.mem_toFinset.mp hf'.1)).1
      (hmem f (Multiset.mem_toFinset.mp hf'.1)).2 hf'.2
  have hT1 : T.card ≤ ∑ f ∈ S, (T.filter fun z ↦ X - C (P z) ∣ specZ z f).card :=
    (card_le_card hcover).trans card_biUnion_le
  have h4 := Finset.sum_lt_sum_of_nonempty hSne hlt
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h4
  have h5 : T.card * ∑ f ∈ S, f.natDegree ≤ T.card * B := Nat.mul_le_mul_left _ hsum
  have h6 := Nat.mul_le_mul_left B hT1
  have := lt_of_le_of_lt h6 (lt_of_lt_of_le h4 h5)
  rw [mul_comm] at this
  exact lt_irrefl _ this

end Johnson

section HenselApp

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F]

-- Evaluation of `F[Z][T]` at the point `(t, z)`.
private noncomputable def evTZ (t z : F) : F[X][X] →+* F :=
  (evalRingHom t).comp (mapRingHom (evalRingHom z))

private theorem evTZ_apply (t z : F) (p : F[X][X]) :
    evTZ t z p = (p.map (evalRingHom z)).eval t := rfl

-- `h(x₀ + X', T + V)`, with coefficients in `F[Z][T]`.
private noncomputable def hexp (h : F[X][X][X]) (x₀ : F) : F[X][X][X][X] :=
  shiftR (C (C x₀)) X (h.map (mapRingHom (C : F[X] →+* F[X][X])))

private theorem hexp_map_evTZ (h : F[X][X][X]) (x₀ t z : F) :
    (hexp h x₀).map (mapRingHom (evTZ t z)) = shift x₀ t (specZ z h) := by
  have hc : (evTZ t z).comp (C : F[X] →+* F[X][X]) = evalRingHom z := by
    ext c <;> simp [evTZ]
  have : (mapRingHom (mapRingHom (evTZ t z))).comp
      ((shiftR (C (C x₀)) X).comp (mapRingHom (mapRingHom (C : F[X] →+* F[X][X])))) =
      (shift x₀ t).toRingHom.comp (specZ z) := by
    refine ringHom_ext (fun p ↦ ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, shiftR_C]
      simp only [specZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom, map_C, shift,
        AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars', taylorAlgHom_apply,
        taylor_C, coe_mapAlgHom, Polynomial.map_taylor, Polynomial.map_map, hc]
      congr 2
      simp [evTZ]
    · simp [shiftR_X, specZ, shift, evTZ]
  exact congrArg (fun φ : F[X][X][X] →+* F[X][X] ↦ φ h) this

-- Translating back: `shift a b f` vanishes at `P(X + a) - b` when `f` vanishes at `P`.
private theorem eval_shift (f : F[X][X]) (P : F[X]) (a b : F) :
    (shift a b f).eval (P.comp (X + C a) - C b) = (f.eval P).comp (X + C a) := by
  have : (evalRingHom (P.comp (X + C a) - C b)).comp (shift a b).toRingHom =
      (compRingHom (X + C a)).comp (evalRingHom P) := by
    refine ringHom_ext (fun p ↦ ?_) ?_
    · simp [shift, taylor_apply]
    · simp [shift]
  exact congrArg (fun φ : F[X][X] →+* F[X] ↦ φ f) this

end HenselApp

section PsiDef

open Polynomial

variable {A : Type*} [CommRing A]

-- Coefficients of `Ĝ(X, W) - W` with `Ĝ(X, W) = (G(D² X, D W) - G(0, 0)) / D²`.
private def psiC (g : ℕ → ℕ → A) (D : A) (a b : ℕ) : A :=
  if 2 ≤ 2 * a + b then g a b * D ^ (2 * a + b - 2) else 0

-- A polynomial in `W` over `A[X]` from its coefficient table.
private noncomputable def psiP (c : ℕ → ℕ → A) (N M : ℕ) : A[X][X] :=
  ∑ b ∈ range (M + 1), ∑ a ∈ range (N + 1), monomial b (monomial a (c a b))

private theorem coeff_psiP (c : ℕ → ℕ → A) (N M a b : ℕ) :
    ((psiP c N M).coeff b).coeff a = if a ≤ N ∧ b ≤ M then c a b else 0 := by
  classical
  have key : ∀ a' b', ((monomial b' (monomial a' (c a' b'))).coeff b).coeff a =
      if b' = b then (if a' = a then c a b else 0) else 0 := by
    intro a' b'
    rw [coeff_monomial]
    split_ifs with h1 h2 <;> simp_all [coeff_monomial]
  simp only [psiP, finsetSum_coeff, key]
  by_cases hb : b ≤ M
  · rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp only [ite_true]
    by_cases ha : a ≤ N
    · rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [ha, hb]
    · rw [Finset.sum_eq_zero (fun a' ha' ↦ by
        have := Finset.mem_range.mp ha'; rw [ite_eq_right (show ¬ a' = a by omega)])]
      simp [ha]
  · rw [Finset.sum_eq_zero (fun b' hb' ↦ by
      have := Finset.mem_range.mp hb'; simp [show b' ≠ b by omega])]
    simp [hb]

private theorem eval_psiP (c : ℕ → ℕ → A) (N M : ℕ) (W : A[X]) :
    (psiP c N M).eval W = ∑ b ∈ range (M + 1), ∑ a ∈ range (N + 1), C (c a b) * X ^ a * W ^ b := by
  simp only [psiP, eval_finsetSum, eval_monomial, C_mul_X_pow_eq_monomial]

private theorem psiP_map {B : Type*} [CommRing B] (φ : A →+* B) (c : ℕ → ℕ → A) (N M : ℕ) :
    (psiP c N M).map (mapRingHom φ) = psiP (fun a b ↦ φ (c a b)) N M := by
  simp [psiP, Polynomial.map_sum, map_monomial]

private theorem psiC_map {B : Type*} [CommRing B] (φ : A →+* B) (g : ℕ → ℕ → A) (D : A) (a b : ℕ) :
    φ (psiC g D a b) = psiC (fun a b ↦ φ (g a b)) (φ D) a b := by
  unfold psiC; split_ifs <;> simp

-- A polynomial in `Y` over `A[X]` as a double sum.
private theorem eval_eq_double_sum (G : A[X][X]) (N M : ℕ) (hM : G.natDegree ≤ M)
    (hN : ∀ b, (G.coeff b).natDegree ≤ N) (W : A[X]) :
    G.eval W = ∑ b ∈ range (M + 1), ∑ a ∈ range (N + 1),
      C ((G.coeff b).coeff a) * X ^ a * W ^ b := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hM)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_lhs => rw [(G.coeff b).as_sum_range' (N + 1) (Nat.lt_succ_of_le (hN b))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial]

-- The scaling identity `G(d² X, d W) = G(0, 0) + d² (W + Ψ(X, W))`.
private theorem double_sum_scale (g : ℕ → ℕ → A) (d : A) (hg : g 0 1 = d) (N M : ℕ)
    (hM : 1 ≤ M) (W : A[X]) :
    ∑ b ∈ range (M + 1), ∑ a ∈ range (N + 1), C (g a b) * (C (d ^ 2) * X) ^ a * (C d * W) ^ b =
      C (g 0 0) + C (d ^ 2) * (W + ∑ b ∈ range (M + 1), ∑ a ∈ range (N + 1),
        C (psiC g d a b) * X ^ a * W ^ b) := by
  classical
  have key : ∀ a b, C (g a b) * (C (d ^ 2) * X) ^ a * (C d * W) ^ b =
      (if a = 0 ∧ b = 0 then C (g 0 0) else 0) + C (d ^ 2) * ((if a = 0 ∧ b = 1 then W else 0) +
        C (psiC g d a b) * X ^ a * W ^ b) := by
    intro a b
    by_cases h2 : 2 ≤ 2 * a + b
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), psiC, ite_eq_left h2, zero_add,
        zero_add]
      obtain ⟨m, hm⟩ : ∃ m, 2 * a + b = m + 2 := ⟨2 * a + b - 2, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      have e : (d ^ 2) ^ a * d ^ b = d ^ 2 * d ^ m := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      simp only [mul_pow, ← C_pow]
      calc C (g a b) * (C ((d ^ 2) ^ a) * X ^ a) * (C (d ^ b) * W ^ b)
          = C (g a b * ((d ^ 2) ^ a * d ^ b)) * X ^ a * W ^ b := by simp only [C_mul]; ring
        _ = C (d ^ 2) * (C (g a b * d ^ m) * X ^ a * W ^ b) := by rw [e]; simp only [C_mul]; ring
    · have hab : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
      rw [psiC, ite_eq_right h2]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp only [pow_zero, mul_one, pow_one, ite_false, and_true, zero_add,
          one_ne_zero, and_false, C_0, zero_mul, add_zero, hg, ite_true]
        rw [show (C (d ^ 2) : A[X]) = C d * C d by rw [← C_mul, sq]]
        ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single 0 (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hb])
      (by simp)]
    rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp
  · congr 1
    rw [Finset.sum_eq_single 1 (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hb])
      (by simp; omega)]
    rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp

private theorem coeff_comp_C_mul_X (p : A[X]) (c : A) (n : ℕ) :
    (p.comp (C c * X)).coeff n = c ^ n * p.coeff n := by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n (fun b _ hb ↦ ite_eq_right (Ne.symm hb)) (fun hn ↦ by
    rw [ite_eq_left rfl, notMem_support_iff.mp hn, zero_mul])]
  rw [ite_eq_left rfl, mul_comm]

end PsiDef

section GoodPoint

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F]

-- The coefficient of `X'^a V^b` in `h(x₀ + X', T + V)`.
private noncomputable def hg (h : F[X][X][X]) (x₀ : F) (a b : ℕ) : F[X][X] :=
  ((hexp h x₀).coeff b).coeff a

-- `∂_Y h (x₀, T)`.
private noncomputable def hD (h : F[X][X][X]) (x₀ : F) : F[X][X] := hg h x₀ 0 1

private noncomputable def hPsi (h : F[X][X][X]) (x₀ : F) (N M : ℕ) : F[X][X][X][X] :=
  psiP (psiC (hg h x₀) (hD h x₀)) N M

-- At a point `(Π(x₀), z)` on `h(x₀, T) = 0` with `∂_Y h ≠ 0` there, where `Π` is a root of
-- `h(·, ·, z)`, the Hensel coefficients give the Taylor coefficients of `Π` at `x₀`.
private theorem hensel_at_point (h : F[X][X][X]) (x₀ : F) (N M : ℕ) (hM : 1 ≤ M)
    (hMd : (hexp h x₀).natDegree ≤ M) (hNd : ∀ b, ((hexp h x₀).coeff b).natDegree ≤ N)
    (z : F) (Pi : F[X]) (hroot : (specZ z h).eval Pi = 0)
    (hd : evTZ (Pi.eval x₀) z (hD h x₀) ≠ 0) (h00 : evTZ (Pi.eval x₀) z (hg h x₀ 0 0) = 0)
    (s : ℕ) (hs : 1 ≤ s) :
    evTZ (Pi.eval x₀) z (hensel (hPsi h x₀ N M) s) =
      (Pi.comp (X + C x₀)).coeff s * (evTZ (Pi.eval x₀) z (hD h x₀)) ^ (2 * s - 1) := by
  set t := Pi.eval x₀ with ht
  set φ := evTZ t z with hφ
  set d := φ (hD h x₀) with hdd
  set V := Pi.comp (X + C x₀) - C t with hV
  have hV0 : V.coeff 0 = 0 := by
    rw [hV, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, eval_comp]
    simp [ht]
  have hGV : ((hexp h x₀).map (mapRingHom φ)).eval V = 0 := by
    rw [hφ, hexp_map_evTZ, hV, eval_shift, hroot, zero_comp]
  rw [eval_eq_double_sum _ N M ((natDegree_map_le).trans hMd)
    (fun b ↦ by rw [coeff_map]; exact (natDegree_map_le).trans (hNd b))] at hGV
  simp only [coeff_map, coe_mapRingHom] at hGV
  set W := C d⁻¹ * V.comp (C (d ^ 2) * X) with hW
  have hdW : C d * W = V.comp (C (d ^ 2) * X) := by
    rw [hW, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, C_1, one_mul]
  have h1 := congr_arg (fun p ↦ p.comp (C (d ^ 2) * X)) hGV
  simp only [zero_comp, Polynomial.sum_comp, mul_comp, pow_comp, C_comp, X_comp] at h1
  rw [← hdW] at h1
  rw [double_sum_scale (fun a b ↦ φ (((hexp h x₀).coeff b).coeff a)) d rfl N M hM W] at h1
  simp only [show φ (((hexp h x₀).coeff 0).coeff 0) = 0 from h00, C_0, zero_add] at h1
  have hΨ : psiP (psiC (fun a b ↦ φ (hg h x₀ a b)) d) N M = (hPsi h x₀ N M).map (mapRingHom φ) := by
    rw [hPsi, psiP_map]
    congr 1
    funext a b
    rw [psiC_map]
  have hroot' : W + ((hPsi h x₀ N M).map (mapRingHom φ)).eval W = 0 := by
    rw [← hΨ, eval_psiP]
    have hd2 : (C (d ^ 2) : F[X]) ≠ 0 := C_ne_zero.mpr (pow_ne_zero 2 hd)
    exact (mul_eq_zero.mp h1).resolve_left hd2
  have hW0 : W.coeff 0 = 0 := by
    rw [hW, coeff_C_mul, coeff_comp_C_mul_X, hV0, mul_zero, mul_zero]
  have hΨ1 : (((hPsi h x₀ N M).map (mapRingHom φ)).coeff 1).coeff 0 = 0 := by
    rw [← hΨ, coeff_psiP, psiC]; simp
  have key := coeff_eq_henselT _ hΨ1 hW0 hroot' s s le_rfl
  rw [henselT_map, coeff_map] at key
  change φ ((henselT (hPsi h x₀ N M) s).coeff s) = _
  rw [← key, hW, coeff_C_mul, coeff_comp_C_mul_X, hV, coeff_sub, coeff_C, ite_eq_right (by omega),
    sub_zero]
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [show 2 * (s' + 1) - 1 = 2 * s' + 1 by omega, ← pow_mul, pow_succ]
  field_simp
  ring

end GoodPoint

section FactorRoot

open Polynomial

variable {F : Type*} [Field F]

-- Some irreducible factor of positive degree of a nonzero `f ∈ F[Z][T]` passes through a
-- `1 / deg f` share of given points `(t z, z)` of `f = 0`, apart from at most `DZ` scalars.
open Classical in
private theorem exists_factor_root {DZ : ℕ} {f : F[X][X]} (hf0 : f ≠ 0) (hfZ : CDeg DZ f)
    (T : Finset F) (t : F → F) (hT : ∀ z ∈ T, evTZ (t z) z f = 0) (hTc : DZ < T.card) :
    ∃ R : F[X][X], Irreducible R ∧ R ∣ f ∧ 1 ≤ R.natDegree ∧
      T.card ≤ DZ + f.natDegree * (T.filter fun z ↦ evTZ (t z) z R = 0).card := by
  classical
  set fs := UniqueFactorizationMonoid.factors f with hfs
  obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.factors_prod (a := f) (by exact hf0)
  have hmem : ∀ g ∈ fs, Irreducible g ∧ g ∣ f := fun g hg ↦
    ⟨UniqueFactorizationMonoid.irreducible_of_factor g hg,
      UniqueFactorizationMonoid.dvd_of_mem_factors hg⟩
  have hcarry : ∀ z ∈ T, ∃ g ∈ fs, evTZ (t z) z g = 0 := by
    intro z hz
    have h1 : evTZ (t z) z fs.prod * evTZ (t z) z (v : F[X][X]) = 0 := by
      rw [← map_mul, hv]; exact hT z hz
    have hu : evTZ (t z) z (v : F[X][X]) ≠ 0 := ((Units.isUnit v).map _).ne_zero
    have h2 := (mul_eq_zero.mp h1).resolve_right hu
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
    obtain ⟨g, hg, hg0⟩ := h2
    exact ⟨g, hg, hg0⟩
  set S0 := fs.toFinset.filter fun g ↦ g.natDegree = 0 with hS0
  set S1 := fs.toFinset.filter fun g ↦ 1 ≤ g.natDegree with hS1
  set c₀ : F[X] := ∏ g ∈ S0, g.coeff 0 with hc₀
  have hC : C c₀ = ∏ g ∈ S0, g := by
    rw [hc₀, map_prod]
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    exact (eq_C_of_natDegree_eq_zero (mem_filter.mp hg).2).symm
  have hc₀0 : c₀ ≠ 0 := by
    rw [hc₀, Finset.prod_ne_zero_iff]
    intro g hg
    have hg' := mem_filter.mp hg
    intro h0
    have := eq_C_of_natDegree_eq_zero hg'.2
    rw [h0, C_0] at this
    exact (hmem g (Multiset.mem_toFinset.mp hg'.1)).1.ne_zero this
  have hdvd : C c₀ ∣ f := by
    rw [hC]
    refine dvd_trans ?_ (Dvd.intro _ hv)
    refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) ?_
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le fs)
  have hc₀deg : c₀.natDegree ≤ DZ := by
    have h1 : c₀ ∣ f.leadingCoeff := (C_dvd_iff_dvd_coeff _ _).mp hdvd _
    exact (natDegree_le_of_dvd h1 (leadingCoeff_ne_zero.mpr hf0)).trans (hfZ _)
  -- the scalars hitting a factor constant in `T`
  set Z0 := T.filter fun z ↦ c₀.eval z = 0 with hZ0
  have hZ0card : Z0.card ≤ DZ := by
    have h5 : Z0 ⊆ c₀.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hc₀0]
      exact (mem_filter.mp hz).2
    exact (card_le_card h5).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' c₀).trans hc₀deg))
  have hcarry1 : ∀ z ∈ T, c₀.eval z ≠ 0 → ∃ g ∈ S1, evTZ (t z) z g = 0 := by
    intro z hz hcz
    obtain ⟨g, hg, hg0⟩ := hcarry z hz
    refine ⟨g, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hg, ?_⟩, hg0⟩
    by_contra hdeg
    have hg0' : g.natDegree = 0 := by omega
    apply hcz
    have hgS0 : g ∈ S0 := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hg, hg0'⟩
    rw [hc₀, eval_prod]
    refine Finset.prod_eq_zero hgS0 ?_
    have := eq_C_of_natDegree_eq_zero hg0'
    rw [this, evTZ_apply] at hg0
    simpa using hg0
  have hS1card : S1.card ≤ f.natDegree := by
    have h0 : (0 : F[X][X]) ∉ fs := fun h ↦ (hmem 0 h).1.ne_zero rfl
    have h1 : (fs.map natDegree).sum = f.natDegree := by
      rw [← natDegree_multiset_prod fs h0, ← hv, natDegree_mul (Multiset.prod_ne_zero h0)
        (Units.ne_zero v), natDegree_eq_zero_of_isUnit (Units.isUnit v), add_zero]
    have h2 : S1.card ≤ ∑ g ∈ S1, g.natDegree := by
      rw [card_eq_sum_ones]
      exact Finset.sum_le_sum fun g hg ↦ (mem_filter.mp hg).2
    have h3 : ∑ g ∈ S1, g.natDegree ≤ (fs.map natDegree).sum := by
      calc ∑ g ∈ S1, g.natDegree ≤ ∑ g ∈ fs.toFinset, g.natDegree :=
            Finset.sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ (fs.map natDegree).sum := by
          rw [Finset.sum_multiset_map_count]
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have : 1 ≤ fs.count g := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hg)
          rw [smul_eq_mul]
          nlinarith
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun z ↦ c₀.eval z = 0)
  have hZ0' : (T.filter fun z ↦ c₀.eval z = 0).card ≤ DZ := hZ0card
  have hS1ne : S1.Nonempty := by
    obtain ⟨z, hz⟩ : (T.filter fun z ↦ ¬ c₀.eval z = 0).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨g, hg, -⟩ := hcarry1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    exact ⟨g, hg⟩
  obtain ⟨R, hRS, hRmax⟩ := Finset.exists_max_image S1
    (fun g ↦ (T.filter fun z ↦ evTZ (t z) z g = 0).card) hS1ne
  have hRS' := mem_filter.mp hRS
  refine ⟨R, (hmem R (Multiset.mem_toFinset.mp hRS'.1)).1,
    (hmem R (Multiset.mem_toFinset.mp hRS'.1)).2, hRS'.2, ?_⟩
  have hcover : (T.filter fun z ↦ ¬ c₀.eval z = 0) ⊆
      S1.biUnion fun g ↦ T.filter fun z ↦ evTZ (t z) z g = 0 := by
    intro z hz
    obtain ⟨g, hg, hg0⟩ := hcarry1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨(mem_filter.mp hz).1, hg0⟩⟩
  have h7 : (T.filter fun z ↦ ¬ c₀.eval z = 0).card ≤
      f.natDegree * (T.filter fun z ↦ evTZ (t z) z R = 0).card :=
    calc _ ≤ _ := card_le_card hcover
      _ ≤ ∑ g ∈ S1, (T.filter fun z ↦ evTZ (t z) z g = 0).card := card_biUnion_le
      _ ≤ ∑ _g ∈ S1, (T.filter fun z ↦ evTZ (t z) z R = 0).card := Finset.sum_le_sum hRmax
      _ = S1.card * (T.filter fun z ↦ evTZ (t z) z R = 0).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hS1card
  have : Z0.card = (T.filter fun z ↦ c₀.eval z = 0).card := rfl
  omega

end FactorRoot

section Frob

open Polynomial

-- Lagrange interpolation through `q`-th powers: if a polynomial of degree `< k` over a field
-- `L` of characteristic `p` takes the value `(w i)^q` at `(α i)^q` for every `i ∈ I`, with
-- `q = p ^ e` and `#I ≥ k`, then one polynomial of degree `< k` over `K` interpolates `w` on `I`.
private theorem exists_interp_of_frob {K L : Type*} [Field K] [Field L] (p e : ℕ) [ExpChar L p]
    (ψ : K →+* L) {n k : ℕ} (α w : Fin n → K) (hα : Function.Injective α)
    (I : Finset (Fin n)) (hkI : k ≤ I.card) (G : L[X]) (hG : G.natDegree < k)
    (hGI : ∀ i ∈ I, G.eval (ψ (α i) ^ p ^ e) = ψ (w i) ^ p ^ e) :
    ∃ P : K[X], P.natDegree < k ∧ ∀ i ∈ I, P.eval (α i) = w i := by
  classical
  obtain ⟨S, hSI, hSk⟩ := Finset.exists_subset_card_eq hkI
  have hinj : Set.InjOn α S := hα.injOn
  set P := Lagrange.interpolate S α w with hP
  have hPdeg : P.degree < k := by rw [← hSk]; exact Lagrange.degree_interpolate_lt _ hinj
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hG; exact absurd hG (Nat.not_lt_zero _)
    · exact h
  have hPnat : P.natDegree < k := by
    rcases eq_or_ne P 0 with h | h
    · rw [h, natDegree_zero]; exact hk0
    · exact (natDegree_lt_iff_degree_lt h).mpr hPdeg
  refine ⟨P, hPnat, ?_⟩
  set fr := (iterateFrobenius L p e) with hfr
  set P' : L[X] := (P.map ψ).map fr with hP'
  have hP'eval : ∀ x : K, P'.eval (ψ x ^ p ^ e) = ψ (P.eval x) ^ p ^ e := by
    intro x
    rw [hP', ← iterateFrobenius_def, eval_map, eval₂_hom, ← iterateFrobenius_def, eval_map,
      eval₂_hom]
  have hnode : Set.InjOn (fun i ↦ ψ (α i) ^ p ^ e) S := by
    intro i _ j _ hij
    have h1 : fr (ψ (α i)) = fr (ψ (α j)) := by simpa [hfr, iterateFrobenius_def] using hij
    exact hα ((fr.comp ψ).injective h1)
  have hEq : P' = G := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq (S.image fun i ↦ ψ (α i) ^ p ^ e) ?_ ?_
    · rw [Finset.card_image_of_injOn hnode, hSk]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [hP']
        refine (degree_map_le).trans_lt ((degree_map_le).trans_lt hPdeg)
      · exact (degree_le_natDegree).trans_lt (by exact_mod_cast hG)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [hP'eval, hGI j (hSI hj), hP, Lagrange.eval_interpolate_at_node _ hinj hj]
  intro i hi
  have h1 := hP'eval (α i)
  rw [hEq, hGI i hi] at h1
  have h2 : fr (ψ (w i)) = fr (ψ (P.eval (α i))) := by simpa [hfr, iterateFrobenius_def] using h1
  exact ((fr.comp ψ).injective h2).symm

end Frob

section Sep

open Polynomial

variable {F : Type*} [Field F]

-- Separable contraction over `F[Z][X]` for a finite field: `H = Hs(Y^(p^e))` with `Hs`
-- separable over the fraction field, recorded by a nonzero discriminant-type resultant.
private theorem exists_contraction [Finite F] {H : F[X][X][X]} (hH : Irreducible H)
    (hdeg : 1 ≤ H.natDegree) :
    ∃ e : ℕ, ∃ Hs : F[X][X][X], expand F[X][X] (ringChar F ^ e) Hs = H ∧
      resultant Hs (derivative Hs) ≠ 0 := by
  classical
  set K := FractionRing F[X][X]
  set φ := algebraMap F[X][X] K with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective F[X][X] K
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite F p
  have : CharP K p := charP_of_injective_ringHom
    (f := φ.comp (algebraMap F F[X][X])) (hφinj.comp (algebraMap F F[X][X]).injective) p
  have hprim : H.IsPrimitive := hH.isPrimitive (by omega)
  have hirr : Irreducible (H.map φ) :=
    (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hH
  obtain ⟨e, g, hg, hge⟩ := exists_separable_of_irreducible p hirr hp0
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ hp0
  set Hs := contract (p ^ e) H with hHs
  have hmap : Hs.map φ = g := by
    have h1 : g = contract (p ^ e) (H.map φ) := by rw [← hge, contract_expand _ hq0]
    rw [h1]
    ext n
    rw [coeff_map, coeff_contract hq0, coeff_contract hq0, coeff_map]
  have hexp : expand F[X][X] (p ^ e) Hs = H := by
    refine map_injective φ hφinj ?_
    rw [map_expand, hmap, hge]
  refine ⟨e, Hs, hexp, fun h0 ↦ ?_⟩
  have hres := resultant_ne_zero g (derivative g) hg
  apply hres
  rw [← hmap, derivative_map]
  have e1 := natDegree_map_eq_of_injective hφinj Hs
  have e2 := natDegree_map_eq_of_injective hφinj (derivative Hs)
  rw [show (Hs.map φ).resultant ((derivative Hs).map φ) =
      (Hs.map φ).resultant ((derivative Hs).map φ) Hs.natDegree (derivative Hs).natDegree by
    rw [e1, e2]]
  rw [resultant_map_map, h0, map_zero]

end Sep

section FrobEval

open Polynomial

variable {F : Type*} [Field F]

-- Evaluating `P ^ (p ^ e)` through its Taylor expansion at `x₀`: only the coefficients at
-- multiples of `p ^ e` survive.
private theorem eval_pow_expChar (p e : ℕ) [ExpChar F p] {k : ℕ} (P : F[X]) (hP : P.natDegree < k)
    (x₀ y : F) :
    (P ^ p ^ e).eval y = ∑ j ∈ range k,
      ((P ^ p ^ e).comp (X + C x₀)).coeff (p ^ e * j) * (y - x₀) ^ (p ^ e * j) := by
  have hq : 0 < p ^ e := pow_pos (expChar_pos F p) e
  set τ := P.comp (X + C x₀) with hτ
  have hτdeg : τ.natDegree < k := by
    rw [hτ, natDegree_comp]; simpa using hP
  have hpow : (P ^ p ^ e).comp (X + C x₀) = expand F (p ^ e) (τ.map (iterateFrobenius F p e)) := by
    rw [pow_comp, ← hτ, ← map_iterateFrobenius_expand p, map_expand]
  have h1 : (P ^ p ^ e).eval y = ((P ^ p ^ e).comp (X + C x₀)).eval (y - x₀) := by
    rw [eval_comp]; simp
  rw [h1, hpow, expand_eval]
  have hdeg : (τ.map (iterateFrobenius F p e)).natDegree < k :=
    lt_of_le_of_lt natDegree_map_le hτdeg
  rw [eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_expand_mul' hq, pow_mul]

end FrobEval


section Agree

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F]

-- `h(x₀ + X', T + V)` at `X' = V = 0` is `h(x₀, T)`.
private theorem hg00_eq (h : F[X][X][X]) (x₀ : F) :
    hg h x₀ 0 0 = h.map (evalRingHom (C x₀)) := by
  have : ((evalRingHom (0 : F[X][X])).comp (evalRingHom (0 : F[X][X][X]))).comp
      ((shiftR (C (C x₀)) X).comp (mapRingHom (mapRingHom (C : F[X] →+* F[X][X])))) =
      mapRingHom (evalRingHom (C x₀)) := by
    refine ringHom_ext (fun p ↦ ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, shiftR_C,
        coe_evalRingHom, eval_C, taylor_eval, zero_add, eval_map]
      rw [eval₂_at_apply]
    · simp [shiftR_X]
  have h2 := congrArg (fun φ : F[X][X][X] →+* F[X][X] ↦ φ h) this
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h2
  rw [hg, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, ← h2]
  rfl

private theorem derivative_shiftR {A : Type*} [CommRing A] (a b : A) (G : A[X][X]) :
    derivative (shiftR a b G) = shiftR a b (derivative G) := by
  simp only [shiftR, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_mapAlgHom, taylorAlgHom_apply]
  rw [derivative_map, taylor_apply, taylor_apply, derivative_comp]
  simp

-- `∂_Y h (x₀, T)`.
private theorem hD_eq (h : F[X][X][X]) (x₀ : F) :
    hD h x₀ = (derivative h).map (evalRingHom (C x₀)) := by
  rw [← hg00_eq, hD, hg, hg, hexp, hexp, ← derivative_map, ← derivative_shiftR]
  rw [coeff_derivative]
  simp

private theorem eval_eval_map' {R : Type*} [CommRing R] (p : R[X][X]) (q : R[X]) (x : R) :
    (p.eval q).eval x = (p.map (evalRingHom x)).eval (q.eval x) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | monomial n a _ => simp

-- At a point `(Π(x₀), z)` with `Π` a root of `h(·, ·, z)`, the polynomial `h(x₀, T)` vanishes.
private theorem evTZ_hg00 (h : F[X][X][X]) (x₀ z : F) (Pi : F[X])
    (hroot : (specZ z h).eval Pi = 0) : evTZ (Pi.eval x₀) z (hg h x₀ 0 0) = 0 := by
  rw [hg00_eq, evTZ_apply, Polynomial.map_map]
  have h1 := congr_arg (fun p ↦ p.eval x₀) hroot
  simp only [eval_zero] at h1
  rw [eval_eval_map'] at h1
  rw [← h1]
  congr 1
  rw [specZ, coe_mapRingHom, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  rw [eval_eval_map', eval_C]

-- The agreement polynomial at position `a` with target `wq` (a polynomial in `Z`).
private noncomputable def agreePoly (h : F[X][X][X]) (x₀ : F) (N M q k : ℕ) (a : F)
    (wq : F[X]) : F[X][X] :=
  hD h x₀ ^ (2 * (q * (k - 1) + 1) - 1) * X +
    ∑ j ∈ Finset.Ico 1 k, hensel (hPsi h x₀ N M) (q * j) *
      hD h x₀ ^ (2 * (q * (k - 1) + 1) - 2 * (q * j)) * C (C ((a - x₀) ^ (q * j))) -
    hD h x₀ ^ (2 * (q * (k - 1) + 1) - 1) * C wq

-- At a good point, the agreement polynomial measures `Π(a) - wq(z)`, with `Π = P ^ q`.
private theorem agree_eval (p e : ℕ) [ExpChar F p] (h : F[X][X][X]) (x₀ : F) (N M k : ℕ)
    (hM : 1 ≤ M) (hMd : (hexp h x₀).natDegree ≤ M)
    (hNd : ∀ b, ((hexp h x₀).coeff b).natDegree ≤ N) (z : F) (P : F[X]) (hPk : P.natDegree < k)
    (hroot : (specZ z h).eval (P ^ p ^ e) = 0)
    (hd : evTZ ((P ^ p ^ e).eval x₀) z (hD h x₀) ≠ 0) (a : F) (wq : F[X]) :
    evTZ ((P ^ p ^ e).eval x₀) z (agreePoly h x₀ N M (p ^ e) k a wq) =
      evTZ ((P ^ p ^ e).eval x₀) z (hD h x₀) ^ (2 * (p ^ e * (k - 1) + 1) - 1) *
        ((P ^ p ^ e).eval a - wq.eval z) := by
  have hq1 : 1 ≤ p ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (expChar_pos F p).ne')
  have h00 := evTZ_hg00 h x₀ z (P ^ p ^ e) hroot
  have hsum := eval_pow_expChar p e P hPk x₀ a
  have hk : 1 ≤ k := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
    coeff_zero_eq_eval_zero, eval_comp] at hsum
  simp only [eval_add, eval_X, eval_C, zero_add] at hsum
  have hX : evTZ ((P ^ p ^ e).eval x₀) z X = (P ^ p ^ e).eval x₀ := by simp [evTZ]
  have hC : ∀ c : F[X], evTZ ((P ^ p ^ e).eval x₀) z (C c) = c.eval z := fun c ↦ by simp [evTZ]
  have hCC : ∀ c : F, evTZ ((P ^ p ^ e).eval x₀) z (C (C c)) = c := fun c ↦ by simp [evTZ]
  have hterm : ∀ j ∈ Finset.Ico 1 k, evTZ ((P ^ p ^ e).eval x₀) z
      (hensel (hPsi h x₀ N M) (p ^ e * j) *
        hD h x₀ ^ (2 * (p ^ e * (k - 1) + 1) - 2 * (p ^ e * j)) *
        C (C ((a - x₀) ^ (p ^ e * j)))) =
      evTZ ((P ^ p ^ e).eval x₀) z (hD h x₀) ^ (2 * (p ^ e * (k - 1) + 1) - 1) *
        (((P ^ p ^ e).comp (X + C x₀)).coeff (p ^ e * j) * (a - x₀) ^ (p ^ e * j)) := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hqj : 1 ≤ p ^ e * j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hqjK : p ^ e * j ≤ p ^ e * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [map_mul, map_mul, map_pow, hCC,
      hensel_at_point h x₀ N M hM hMd hNd z (P ^ p ^ e) hroot hd h00 (p ^ e * j) hqj]
    have e1 : 2 * (p ^ e * (k - 1) + 1) - 1 =
        (2 * (p ^ e * j) - 1) + (2 * (p ^ e * (k - 1) + 1) - 2 * (p ^ e * j)) := by omega
    rw [e1, pow_add]
    ring
  rw [agreePoly]
  simp only [map_sub, map_add, map_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, map_mul, map_pow, hX, map_mul, map_pow,
    hC]
  ring

end Agree

section Bezout

open Polynomial

variable {F : Type*} [Field F]

-- Bezout-type count against an irreducible `R` of positive degree that does not divide `A`.
private theorem card_common_root_irred {R A : F[X][X]} (hR : Irreducible R)
    (hR1 : 1 ≤ R.natDegree) (hRA : ¬ R ∣ A) {DR DA : ℕ} (hRZ : CDeg DR R) (hAZ : CDeg DA A)
    (S : Finset F) (t : F → F) (hS : ∀ z ∈ S, evTZ (t z) z R = 0 ∧ evTZ (t z) z A = 0) :
    S.card ≤ R.natDegree * DA + A.natDegree * DR := by
  classical
  set φ := algebraMap F[X] (RatFunc F) with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  have hprim : R.IsPrimitive := hR.isPrimitive (by omega)
  have hirr : Irreducible (R.map φ) :=
    (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hR
  have hndvd : ¬ R.map φ ∣ A.map φ := fun h ↦ hRA (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop : IsCoprime (R.map φ) (A.map φ) := (hirr.coprime_iff_not_dvd).mpr hndvd
  have hres : resultant R A R.natDegree A.natDegree ≠ 0 := by
    intro h0
    have h1 := resultant_ne_zero (R.map φ) (A.map φ) hcop
    rw [natDegree_map_eq_of_injective hφinj, natDegree_map_eq_of_injective hφinj,
      resultant_map_map, h0, map_zero] at h1
    exact h1 rfl
  refine card_common_root_le R A R.natDegree A.natDegree DR DA (Or.inl (by omega)) le_rfl le_rfl
    hRZ hAZ hres S fun z hz ↦ ⟨t z, ?_, ?_⟩
  · simpa [evTZ_apply] using (hS z hz).1
  · simpa [evTZ_apply] using (hS z hz).2

end Bezout

section Bounds

open Polynomial

variable {F : Type*} [Field F]

private theorem degPred_cdeg : DegPred (fun d (p : F[X][X]) ↦ CDeg d p) where
  zero d i := by simp
  one i := by rw [coeff_one]; split_ifs <;> simp
  mono h hd := h.mono hd
  add hx hy := hx.add hy
  neg hx i := by rw [coeff_neg, natDegree_neg]; exact hx i
  mul hx hy := hx.mul hy

-- `T`-degrees of the coefficients of `h(x₀ + X', T + V)`.
private theorem hg_natDegree_le (h : F[X][X][X]) (x₀ : F) (a b : ℕ) :
    (hg h x₀ a b).natDegree ≤ h.natDegree := by
  have := pcoeff_shiftR (P := fun d (p : F[X][X]) ↦ p.natDegree ≤ d) degPred_natDegree
    (d := 0) (L := 1) (B := h.natDegree) (Q := h.map (mapRingHom (C : F[X] →+* F[X][X])))
    (fun j i ↦ by simp [coeff_map]) natDegree_map_le (a := C (C x₀)) (b := X)
    (by simp) natDegree_X_le b a
  simpa [hg, hexp] using this

-- `Z`-degrees of the coefficients of `h(x₀ + X', T + V)`.
private theorem hg_cdeg {DZ : ℕ} {h : F[X][X][X]} (hh : CDeg2 DZ h) (x₀ : F) (a b : ℕ) :
    CDeg DZ (hg h x₀ a b) := by
  have := pcoeff_shiftR (P := fun d (p : F[X][X]) ↦ CDeg d p) degPred_cdeg
    (d := DZ) (L := 0) (B := h.natDegree) (Q := h.map (mapRingHom (C : F[X] →+* F[X][X])))
    (fun j i ↦ by
      simp only [coeff_map, coe_mapRingHom]
      exact CDeg.C (hh j i)) natDegree_map_le (a := C (C x₀)) (b := X)
    (CDeg.C (by simp)) CDeg.X b a
  simpa [hg, hexp] using this

-- Degrees of the translate itself, in `V` and in `X'`.
private theorem hexp_natDegree_le (h : F[X][X][X]) (x₀ : F) :
    (hexp h x₀).natDegree ≤ h.natDegree := by
  rw [hexp, shiftR]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_mapAlgHom, taylorAlgHom_apply]
  exact natDegree_map_le.trans ((natDegree_taylor _ _).le.trans natDegree_map_le)

private theorem hexp_coeff_natDegree_le {dX : ℕ} {h : F[X][X][X]}
    (hdX : ∀ j, (h.coeff j).natDegree ≤ dX) (x₀ : F) (b : ℕ) :
    ((hexp h x₀).coeff b).natDegree ≤ dX := by
  rw [hexp, shiftR]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_mapAlgHom, taylorAlgHom_apply, coeff_map, natDegree_taylor]
  have := pcoeff_taylor (P := fun d (p : F[X][X][X]) ↦ p.natDegree ≤ d) degPred_natDegree
    (d := dX) (p := h.map (mapRingHom (C : F[X] →+* F[X][X])))
    (fun j ↦ by rw [coeff_map]; exact natDegree_map_le.trans (hdX j)) (a := C X) (by simp) b
  exact this

-- Degree bounds for the Hensel coefficients.
private theorem hensel_bound {P : ℕ → F[X][X] → Prop} (hP : DegPred P) {γ : ℕ}
    (h : F[X][X][X]) (x₀ : F) (N M : ℕ) (hg : ∀ a b, P γ (hg h x₀ a b)) (s : ℕ) :
    P ((2 * s - 1) * γ) (hensel (hPsi h x₀ N M) s) := by
  refine henselT_bound hP γ _ ?_ ?_ s s
  · rw [hPsi, coeff_psiP, psiC]; simp
  · intro a b
    rw [hPsi, coeff_psiP]
    split_ifs with h1
    · rw [psiC]
      split_ifs with h2
      · refine hP.mono (hP.mul (hg a b) (hP.pow (hg 0 1) _)) (le_of_eq ?_)
        have : 1 + (2 * a + b - 2) = 2 * a + b - 1 := by omega
        rw [← this, add_mul, one_mul]
      · exact hP.zero _
    · exact hP.zero _

-- Degree bounds for the agreement polynomial.
private theorem agreePoly_natDegree_le {γ : ℕ} (h : F[X][X][X]) (x₀ : F) (N M q k : ℕ)
    (hq : 1 ≤ q) (hg : ∀ a b, (hg h x₀ a b).natDegree ≤ γ) (a : F) (wq : F[X]) :
    (agreePoly h x₀ N M q k a wq).natDegree ≤ (2 * (q * (k - 1) + 1) - 1) * γ + 1 := by
  have hP := degPred_natDegree (R := F[X])
  have hD : (hD h x₀).natDegree ≤ γ := hg 0 1
  rw [agreePoly]
  refine hP.sub (hP.add ?_ (hP.sum _ _ fun j hj ↦ ?_)) ?_
  · exact hP.mul (hP.pow hD _) natDegree_X_le
  · have hj' := Finset.mem_Ico.mp hj
    have h1 := hensel_bound hP h x₀ N M hg (q * j)
    refine hP.mono (hP.mul (hP.mul h1 (hP.pow hD _)) (by simp : (C (C ((a - x₀) ^ (q * j))) :
      F[X][X]).natDegree ≤ 0)) ?_
    have hqj : q * j ≤ q * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    have hqj1 : 1 ≤ q * j := Nat.mul_pos hq (by omega)
    have e1 : (2 * (q * j) - 1) * γ + (2 * (q * (k - 1) + 1) - 2 * (q * j)) * γ + 0 ≤
        (2 * (q * (k - 1) + 1) - 1) * γ := by
      rw [add_zero, ← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · exact hP.mono (hP.mul (hP.pow hD _) (by simp : (C wq : F[X][X]).natDegree ≤ 0)) (by omega)

private theorem agreePoly_cdeg {γ dw : ℕ} (h : F[X][X][X]) (x₀ : F) (N M q k : ℕ)
    (hq : 1 ≤ q) (hg : ∀ a b, CDeg γ (hg h x₀ a b)) (a : F) (wq : F[X]) (hwq : wq.natDegree ≤ dw) :
    CDeg ((2 * (q * (k - 1) + 1) - 1) * γ + dw) (agreePoly h x₀ N M q k a wq) := by
  have hP := degPred_cdeg (F := F)
  have hD : CDeg γ (hD h x₀) := hg 0 1
  rw [agreePoly]
  refine hP.sub (hP.add ?_ (hP.sum _ _ fun j hj ↦ ?_)) ?_
  · exact hP.mono (hP.mul (hP.pow hD _) CDeg.X) (by omega)
  · have hj' := Finset.mem_Ico.mp hj
    have h1 := hensel_bound hP h x₀ N M hg (q * j)
    refine hP.mono (hP.mul (hP.mul h1 (hP.pow hD _)) (CDeg.C (d := 0) (c := C ((a - x₀) ^ (q * j)))
      (by simp))) ?_
    have hqj : q * j ≤ q * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    have hqj1 : 1 ≤ q * j := Nat.mul_pos hq (by omega)
    have e1 : (2 * (q * j) - 1) * γ + (2 * (q * (k - 1) + 1) - 2 * (q * j)) * γ ≤
        (2 * (q * (k - 1) + 1) - 1) * γ := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · exact hP.mul (hP.pow hD _) (CDeg.C hwq)

end Bounds

section BasePoint

open Polynomial

variable {F : Type*} [Field F]

private theorem coeff_eval_C (c : F[X][X]) (x : F) (s : ℕ) :
    (c.eval (C x)).coeff s =
      (∑ j ∈ range (c.natDegree + 1), C ((c.coeff j).coeff s) * X ^ j).eval x := by
  rw [eval_eq_sum_range, finsetSum_coeff, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← C_pow, coeff_mul_C, eval_mul, eval_C, eval_pow, eval_X]

-- A base point where a nonzero `c ∈ F[Z][X]` does not vanish identically in `Z`.
private theorem exists_eval_C_ne_zero {c : F[X][X]} (hc : c ≠ 0) (T : Finset F)
    (hT : c.natDegree < T.card) : ∃ x₀ ∈ T, c.eval (C x₀) ≠ 0 := by
  classical
  set cs : F[X] := ∑ j ∈ range (c.natDegree + 1),
    C ((c.coeff j).coeff (c.coeff c.natDegree).natDegree) * X ^ j with hcs
  have hcs0 : cs ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p ↦ p.coeff c.natDegree) h0
    simp only [hcs, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single c.natDegree (fun b _ hb ↦ ite_eq_right (Ne.symm hb)) (by simp),
      ite_eq_left rfl] at h1
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hc) h1
  have hcsdeg : cs.natDegree ≤ c.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  by_contra hall
  push Not at hall
  refine hcs0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' cs T (fun x hx ↦ ?_) (by omega))
  rw [hcs, ← coeff_eval_C, hall x hx, coeff_zero]

-- An irreducible factor of positive degree of `Hs(x₀, T)` does not divide `∂_Y Hs (x₀, T)`
-- when the resultant of `Hs` and `∂_Y Hs` does not vanish at `x₀`.
private theorem not_dvd_derivative {Hs : F[X][X][X]} {x₀ : F} (hm : 1 ≤ Hs.natDegree)
    (hΔ : (resultant Hs (derivative Hs)).eval (C x₀) ≠ 0) {R : F[X][X]} (hR1 : 1 ≤ R.natDegree)
    (hRf : R ∣ Hs.map (evalRingHom (C x₀))) :
    ¬ R ∣ (derivative Hs).map (evalRingHom (C x₀)) := by
  intro hRD
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (Hs.map (evalRingHom (C x₀)))
    ((derivative Hs).map (evalRingHom (C x₀)))
    (natDegree_map_le : (Hs.map (evalRingHom (C x₀))).natDegree ≤ Hs.natDegree)
    (natDegree_map_le : ((derivative Hs).map (evalRingHom (C x₀))).natDegree ≤
      (derivative Hs).natDegree) (Or.inl (by omega))
  rw [resultant_map_map, coe_evalRingHom] at hab
  have hdvd : R ∣ C ((resultant Hs (derivative Hs)).eval (C x₀)) := by
    rw [← hab]
    exact dvd_add (Dvd.dvd.mul_right hRf _) (Dvd.dvd.mul_right hRD _)
  have := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hΔ)
  rw [natDegree_C] at this
  omega

end BasePoint

section LStep

open Polynomial

variable {F : Type*} [Field F]

-- From agreement polynomials divisible by an irreducible `R`, an interpolating polynomial over
-- `F(Z)`: computed in the field `F(Z)[T] / (R)`.
private theorem interp_of_agree (p e : ℕ) [Fact p.Prime] [CharP F p] (h : F[X][X][X]) (x₀ : F)
    (N M k : ℕ) (hk : 1 ≤ k) {n : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (wz : Fin n → F[X]) {R : F[X][X]} (hR : Irreducible R) (hR1 : 1 ≤ R.natDegree)
    (hRD : ¬ R ∣ hD h x₀) (I : Finset (Fin n)) (hkI : k ≤ I.card)
    (hI : ∀ i ∈ I, R ∣ agreePoly h x₀ N M (p ^ e) k (α i) (wz i ^ p ^ e)) :
    ∃ P : (RatFunc F)[X], P.natDegree < k ∧ ∀ i ∈ I,
      P.eval (algebraMap F[X] (RatFunc F) (C (α i))) = algebraMap F[X] (RatFunc F) (wz i) := by
  classical
  set φ := algebraMap F[X] (RatFunc F) with hφ
  have hφinj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  have hprim : R.IsPrimitive := hR.isPrimitive (by omega)
  have hirr : Irreducible (R.map φ) :=
    (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hR
  have : Fact (Irreducible (R.map φ)) := ⟨hirr⟩
  set ψ' : RatFunc F →+* AdjoinRoot (R.map φ) := AdjoinRoot.of (R.map φ) with hψ'
  set ψ : F[X][X] →+* AdjoinRoot (R.map φ) := (AdjoinRoot.mk (R.map φ)).comp (mapRingHom φ)
    with hψ
  have hψC : ∀ c : F[X], ψ (C c) = ψ' (φ c) := fun c ↦ by
    simp [hψ, hψ', AdjoinRoot.mk_C]
  have : CharP (AdjoinRoot (R.map φ)) p :=
    charP_of_injective_ringHom (f := ψ'.comp (algebraMap F (RatFunc F))) (RingHom.injective _) p
  have hψR : ∀ g : F[X][X], R ∣ g → ψ g = 0 := by
    rintro g ⟨c, rfl⟩
    simp [hψ, AdjoinRoot.mk_self]
  have hd : ψ (hD h x₀) ≠ 0 := by
    intro h0
    rw [hψ, RingHom.comp_apply, coe_mapRingHom, AdjoinRoot.mk_eq_zero] at h0
    exact hRD (hprim.dvd_of_fraction_map_dvd_fraction_map h0)
  set d := ψ (hD h x₀) with hdd
  set c₀ := ψ' (φ (C x₀)) with hc₀
  set G : (AdjoinRoot (R.map φ))[X] := C (ψ X) + ∑ j ∈ Finset.Ico 1 k,
    C (ψ (hensel (hPsi h x₀ N M) (p ^ e * j)) / d ^ (2 * (p ^ e * j) - 1)) *
      (X - C (c₀ ^ p ^ e)) ^ j with hG
  have hGdeg : G.natDegree < k := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by rw [natDegree_C]; omega) ?_)
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun j hj ↦ ?_) (by omega)
    have hj' := Finset.mem_Ico.mp hj
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    rw [natDegree_X_sub_C, mul_one]
    omega
  refine exists_interp_of_frob p e ψ' (fun i ↦ φ (C (α i))) (fun i ↦ φ (wz i))
    (fun i j hij ↦ hα (C_injective (hφinj hij))) I hkI G hGdeg fun i hi ↦ ?_
  have h0 := hψR _ (hI i hi)
  rw [agreePoly] at h0
  simp only [map_sub, map_add, map_mul, map_pow, map_sum, hψC] at h0
  simp only [hG, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X]
  have hq : 1 ≤ p ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hterm : ∀ j ∈ Finset.Ico 1 k,
      d ^ (2 * (p ^ e * (k - 1) + 1) - 1) * (ψ (hensel (hPsi h x₀ N M) (p ^ e * j)) /
        d ^ (2 * (p ^ e * j) - 1) * (ψ' (φ (C (α i))) ^ p ^ e - c₀ ^ p ^ e) ^ j) =
      ψ (hensel (hPsi h x₀ N M) (p ^ e * j)) *
        d ^ (2 * (p ^ e * (k - 1) + 1) - 2 * (p ^ e * j)) *
          (ψ' (φ (C (α i))) - c₀) ^ (p ^ e * j) := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hqj : 1 ≤ p ^ e * j := Nat.mul_pos hq (by omega)
    have hqjK : p ^ e * j ≤ p ^ e * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_mul, sub_pow_expChar_pow]
    have e1 : 2 * (p ^ e * (k - 1) + 1) - 1 =
        (2 * (p ^ e * j) - 1) + (2 * (p ^ e * (k - 1) + 1) - 2 * (p ^ e * j)) := by omega
    rw [e1, pow_add]
    field_simp
  have hmain : d ^ (2 * (p ^ e * (k - 1) + 1) - 1) *
      (ψ X + ∑ j ∈ Finset.Ico 1 k, ψ (hensel (hPsi h x₀ N M) (p ^ e * j)) /
        d ^ (2 * (p ^ e * j) - 1) * (ψ' (φ (C (α i))) ^ p ^ e - c₀ ^ p ^ e) ^ j) =
      d ^ (2 * (p ^ e * (k - 1) + 1) - 1) * ψ' (φ (wz i)) ^ p ^ e := by
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm]
    simp only [hc₀] at h0 ⊢
    linear_combination h0
  exact mul_left_cancel₀ (pow_ne_zero _ hd) hmain

end LStep

section Core

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F] [DecidableEq F]

private theorem coeff_swap {R0 : Type*} [CommRing R0] (P : R0[X][X]) (i j : ℕ) :
    ((Bivariate.swap (R := R0) P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j' q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial i' c =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]

-- Degree bounds of the coefficients pass to divisors.
private theorem innerDeg_of_dvd {R0 : Type*} [CommRing R0] [IsDomain R0] {f g : R0[X][X]}
    (hfg : f ∣ g) (hg0 : g ≠ 0) {d : ℕ} (hg : ∀ j, (g.coeff j).natDegree ≤ d) :
    ∀ j, (f.coeff j).natDegree ≤ d := by
  have h1 : (Bivariate.swap (R := R0) g).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [coeff_swap, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hg j) hi)
  have h2 : (Bivariate.swap (R := R0) f).natDegree ≤ d :=
    (natDegree_le_of_dvd (_root_.map_dvd (Bivariate.swap (R := R0)) hfg)
      (fun h ↦ hg0 ((Bivariate.swap (R := R0)).injective (by rw [h, map_zero])))).trans h1
  intro j
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hi), coeff_zero]

-- A good scalar gives a polynomial of degree `< k` agreeing on `n - e` positions.
private theorem exists_good_poly {n k l e : ℕ} {α : Fin n → F} (hk : 1 ≤ k)
    (u : Fin l → Fin n → F) {z : F}
    (hz : ∃ v ∈ code α k, hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ P : F[X], P.natDegree < k ∧
      n - e ≤ (univ.filter fun i ↦ P.eval (α i) = (wZ u i).eval z).card := by
  classical
  obtain ⟨c, hc, hdist⟩ := hz
  obtain ⟨p, hp, rfl⟩ := mem_code.mp hc
  refine ⟨p, ?_, ?_⟩
  · rcases eq_or_ne p 0 with rfl | hp0
    · simp only [natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt hp0).mpr hp
  · have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i ↦ p.eval (α i) = (wZ u i).eval z)
    have h2 : (univ.filter fun i ↦ ¬ p.eval (α i) = (wZ u i).eval z).card ≤ e := by
      refine le_trans (le_of_eq ?_) hdist
      unfold hammingDist
      congr 1
      ext i
      simp [encode, eval_wZ, eq_comm]
    simp only [card_univ, Fintype.card_fin] at h1
    omega

end Core

section Core2

open Polynomial Cslib.CodingTheory.GuruswamiSudan

variable {F : Type*} [Field F] [DecidableEq F]

-- The Johnson-regime argument with explicit interpolation parameters.
private theorem johnson_core [Finite F] {n k l e : ℕ} (α : Fin n → F)
    (hα : Function.Injective α) (hk : 1 ≤ k) (hke : k ≤ n - e) (u : Fin l → Fin n → F)
    (r D B DZ : ℕ) (hDr : D < (n - e) * r)
    (hcount : n * (r * (r + 1) / 2) * (DZ + (l - 1) * B + 1) <
      ((range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + k * ij.2 ≤ D).card *
        (DZ + 1))
    (T : Finset F)
    (hT : DZ + (2 * (2 * k - 1) * n * B ^ 2 * DZ + n * B ^ 2 * (l - 1) + n * B * DZ +
      2 * B ^ 2 * DZ + B * DZ) + 2 * B * D < T.card)
    (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ P : (RatFunc F)[X], P.natDegree < k ∧ ∃ S : Finset (Fin n), n - e ≤ S.card ∧
      ∀ i ∈ S, P.eval (algebraMap F[X] (RatFunc F) (C (α i))) =
        algebraMap F[X] (RatFunc F) (wZ u i) := by
  classical
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  have hpp : p.Prime :=
    (CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨Q, hQ0, hQB, hQZ, hQw', hQm⟩ := exists_interpolant_Z α u k B D r DZ hcount
  have hQw : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i + (k - 1) * j ≤ D := fun j i h ↦
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le k 1)) _) (hQw' j i h)
  choose! P hPdeg hPag using fun z (hz : z ∈ T) ↦ exists_good_poly hk u (hgood z hz)
  -- scalars where `Q` survives
  set T1 := T.filter fun z ↦ specZ z Q ≠ 0 with hT1
  have hT1c : T.card ≤ DZ + T1.card := by
    obtain ⟨j, hj⟩ : ∃ j, Q.coeff j ≠ 0 := ⟨Q.natDegree, leadingCoeff_ne_zero.mpr hQ0⟩
    obtain ⟨i, hi⟩ : ∃ i, (Q.coeff j).coeff i ≠ 0 :=
      ⟨(Q.coeff j).natDegree, leadingCoeff_ne_zero.mpr hj⟩
    have hsub : T.filter (fun z ↦ ¬ specZ z Q ≠ 0) ⊆ ((Q.coeff j).coeff i).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hi]
      have h0 : specZ z Q = 0 := by simpa using (mem_filter.mp hz).2
      have := coeff_specZ z Q i j
      rw [h0] at this
      simp only [coeff_zero] at this
      exact this.symm
    have h1 := card_filter_add_card_filter_not (s := T) (fun z ↦ specZ z Q ≠ 0)
    rw [← hT1] at h1
    have h2 := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (hQZ j i)))
    omega
  have hdvdQ : ∀ z ∈ T1, X - C (P z) ∣ specZ z Q := by
    intro z hz
    have hzT := (mem_filter.mp hz).1
    refine X_sub_C_dvd_specZ hα u hQw hQm z (by have := hPdeg z hzT; omega) ?_
    exact lt_of_lt_of_le hDr (Nat.mul_le_mul_right _ (hPag z hzT))
  -- arithmetic consequences of the count
  have hT1pos : T1.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨H, hHirr, hHQ, hH1, hHc⟩ := exists_factor_many hQ0 hQB T1 hT1pos P
    fun z hz ↦ ⟨(mem_filter.mp hz).2, hdvdQ z hz⟩
  set TH := T1.filter fun z ↦ X - C (P z) ∣ specZ z H with hTH
  have hHB : H.natDegree ≤ B := (natDegree_le_of_dvd hHQ hQ0).trans hQB
  obtain ⟨e', Hs, hexpHs, hΔ⟩ := exists_contraction hHirr hH1
  rw [← hp] at hexpHs
  set q := p ^ e' with hq
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)
  set m := Hs.natDegree with hm
  have hHm : H.natDegree = m * q := by rw [← hexpHs, natDegree_expand]
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, zero_mul] at hHm; omega
    · exact h
  have hmq : m * q ≤ B := hHm ▸ hHB
  have hmB : m ≤ B := le_trans (Nat.le_mul_of_pos_right m hq1) hmq
  have hcoeffHs : ∀ j, Hs.coeff j = H.coeff (j * q) := fun j ↦ by
    rw [← hexpHs, coeff_expand_mul (by omega)]
  have hHZ : CDeg2 DZ H := cdeg2_of_dvd hHQ hQ0 hQZ
  have hHsZ : CDeg2 DZ Hs := fun j ↦ by rw [hcoeffHs]; exact hHZ _
  have hQX : ∀ j, (Q.coeff j).natDegree ≤ D := fun j ↦ by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_contra h0
    have := hQw j i h0
    omega
  have hHX := innerDeg_of_dvd hHQ hQ0 hQX
  have hHsX : ∀ j, (Hs.coeff j).natDegree ≤ D := fun j ↦ by rw [hcoeffHs]; exact hHX _
  have hroot : ∀ z ∈ TH, (specZ z Hs).eval (P z ^ q) = 0 := by
    intro z hz
    have h1 := (dvd_iff_isRoot.mp (mem_filter.mp hz).2)
    rw [IsRoot.def, ← hexpHs, specZ, coe_mapRingHom, map_expand, expand_eval] at h1
    exact h1
  -- the base point
  have hHs0 : Hs ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hm; omega
  set c := resultant Hs (derivative Hs) * Hs.leadingCoeff with hc
  have hc0 : c ≠ 0 := mul_ne_zero hΔ (leadingCoeff_ne_zero.mpr hHs0)
  have hcdeg : c.natDegree ≤ 2 * B * D := by
    have h1 : (resultant Hs (derivative Hs)).natDegree ≤ m * D + (derivative Hs).natDegree * D :=
      natDegree_resultant_le Hs (derivative Hs) m (derivative Hs).natDegree D D hHsX
        (fun i ↦ by
          rw [coeff_derivative]
          refine natDegree_mul_le.trans ?_
          have h0 : ((i : F[X][X]) + 1).natDegree = 0 := by
            rw [← Nat.cast_succ, natDegree_natCast]
          rw [h0, add_zero]
          exact hHsX _)
    have h2 : (derivative Hs).natDegree ≤ m - 1 := natDegree_derivative_le Hs
    have h3 : Hs.leadingCoeff.natDegree ≤ D := hHsX _
    refine natDegree_mul_le.trans ?_
    have h4 : (derivative Hs).natDegree * D ≤ (m - 1) * D := Nat.mul_le_mul_right _ h2
    have h5 : m * D + (m - 1) * D + D ≤ 2 * B * D := by
      have : m * D + (m - 1) * D + D = 2 * m * D := by
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [hm', Nat.add_sub_cancel]; ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨x₀, -, hx₀⟩ := exists_eval_C_ne_zero hc0 T (by omega)
  rw [hc, eval_mul] at hx₀
  have hΔx₀ := left_ne_zero_of_mul hx₀
  have hlcx₀ := right_ne_zero_of_mul hx₀
  set f := Hs.map (evalRingHom (C x₀)) with hf
  have hfdeg : f.natDegree = m := natDegree_map_of_leadingCoeff_ne_zero _ hlcx₀
  have hf0 : f ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hfdeg; omega
  have hfZ : CDeg DZ f := by rw [hf, ← hg00_eq]; exact hg_cdeg hHsZ x₀ 0 0
  set t : F → F := fun z ↦ (P z ^ q).eval x₀ with ht
  have hfroot : ∀ z ∈ TH, evTZ (t z) z f = 0 := fun z hz ↦ by
    rw [hf, ← hg00_eq]; exact evTZ_hg00 Hs x₀ z (P z ^ q) (hroot z hz)
  -- the count
  set K := q * (k - 1) + 1 with hK
  set Nb := m * ((2 * K - 1) * DZ + q * (l - 1)) + ((2 * K - 1) * m + 1) * DZ with hNbdef
  have hNb : Nb ≤ 2 * (2 * k - 1) * B * DZ + B * (l - 1) + DZ := by
    have h1 : m * (2 * K - 1) ≤ (2 * k - 1) * B := by
      have : m * (2 * K - 1) = 2 * (k - 1) * (m * q) + m := by
        have e0 : 2 * K - 1 = 2 * (q * (k - 1)) + 1 := by omega
        rw [e0]; ring
      rw [this]
      have : 2 * (k - 1) * (m * q) ≤ 2 * (k - 1) * B := Nat.mul_le_mul_left _ hmq
      have : (2 * k - 1) * B = 2 * (k - 1) * B + B := by
        have e0 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [e0]; ring
      omega
    have h2 : m * (q * (l - 1)) ≤ B * (l - 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hmq
    have e1 : Nb = 2 * (m * (2 * K - 1)) * DZ + m * (q * (l - 1)) + DZ := by rw [hNbdef]; ring
    have h3 : 2 * (m * (2 * K - 1)) * DZ ≤ 2 * ((2 * k - 1) * B) * DZ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    have e2 : 2 * ((2 * k - 1) * B) * DZ = 2 * (2 * k - 1) * B * DZ := by ring
    omega
  set X0 := m * (n * Nb + 2 * m * DZ) + DZ with hX0
  have hX0 : X0 < TH.card := by
    set Y := 2 * (2 * k - 1) * n * B ^ 2 * DZ + n * B ^ 2 * (l - 1) + n * B * DZ +
      2 * B ^ 2 * DZ + B * DZ with hY
    have hYT : Y < T1.card := by omega
    have hBX : B * X0 ≤ m * Y := by
      have h1 : B * DZ ≤ m * (B * DZ) := Nat.le_mul_of_pos_left _ hm1
      have h2 : B * (m * (2 * m * DZ)) ≤ m * (2 * B ^ 2 * DZ) := by
        have : m * B ≤ B * B := Nat.mul_le_mul_right _ hmB
        calc B * (m * (2 * m * DZ)) = m * (2 * (m * B) * DZ) := by ring
          _ ≤ m * (2 * (B * B) * DZ) := Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
          _ = m * (2 * B ^ 2 * DZ) := by ring
      have h3 : B * (m * (n * Nb)) ≤ m * (2 * (2 * k - 1) * n * B ^ 2 * DZ + n * B ^ 2 * (l - 1) +
          n * B * DZ) := by
        calc B * (m * (n * Nb)) = m * (n * B * Nb) := by ring
          _ ≤ m * (n * B * (2 * (2 * k - 1) * B * DZ + B * (l - 1) + DZ)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hNb)
          _ = _ := by ring
      calc B * X0 = B * (m * (n * Nb)) + B * (m * (2 * m * DZ)) + B * DZ := by rw [hX0]; ring
        _ ≤ m * (2 * (2 * k - 1) * n * B ^ 2 * DZ + n * B ^ 2 * (l - 1) + n * B * DZ) +
            m * (2 * B ^ 2 * DZ) + m * (B * DZ) := by omega
        _ = m * Y := by rw [hY]; ring
    have h4 : m * Y < m * q * T1.card := by
      calc m * Y < m * T1.card := Nat.mul_lt_mul_of_pos_left hYT hm1
        _ ≤ m * q * T1.card := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right m hq1)
    have h5 : T1.card * H.natDegree ≤ B * TH.card := hHc
    rw [hHm] at h5
    have h6 : B * X0 < B * TH.card := by
      calc B * X0 ≤ m * Y := hBX
        _ < m * q * T1.card := h4
        _ = T1.card * (m * q) := by ring
        _ ≤ B * TH.card := h5
    exact Nat.lt_of_mul_lt_mul_left h6
  -- the curve factor
  obtain ⟨R, hRirr, hRf, hR1, hTHc⟩ := exists_factor_root hf0 hfZ TH t hfroot (by omega)
  rw [hfdeg] at hTHc
  set TR := TH.filter fun z ↦ evTZ (t z) z R = 0 with hTR
  have hTRc : n * Nb + 2 * m * DZ < TR.card := by
    have hTHc' : TH.card ≤ DZ + m * TR.card := by convert hTHc
    have : m * (n * Nb + 2 * m * DZ) < m * TR.card := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hRm : R.natDegree ≤ m := hfdeg ▸ natDegree_le_of_dvd hRf hf0
  have hRZ : CDeg DZ R := innerDeg_of_dvd hRf hf0 hfZ
  have hRD : ¬ R ∣ hD Hs x₀ := by
    rw [hD_eq]; exact not_dvd_derivative hm1 hΔx₀ hR1 hRf
  have hDm : (hD Hs x₀).natDegree ≤ m := hg_natDegree_le Hs x₀ 0 1
  have hDZ : CDeg DZ (hD Hs x₀) := hg_cdeg hHsZ x₀ 0 1
  set TR' := TR.filter fun z ↦ evTZ (t z) z (hD Hs x₀) ≠ 0 with hTR'
  have hTR'c : n * Nb < TR'.card := by
    have h1 : TR'.card + (TR.filter fun z ↦ ¬ evTZ (t z) z (hD Hs x₀) ≠ 0).card = TR.card :=
      card_filter_add_card_filter_not (s := TR) (fun z ↦ evTZ (t z) z (hD Hs x₀) ≠ 0)
    have h2 := card_common_root_irred hRirr hR1 hRD hRZ hDZ
      (TR.filter fun z ↦ ¬ evTZ (t z) z (hD Hs x₀) ≠ 0) t fun z hz ↦
        ⟨(mem_filter.mp (mem_filter.mp hz).1).2, by simpa using (mem_filter.mp hz).2⟩
    have h3 : R.natDegree * DZ + (hD Hs x₀).natDegree * DZ ≤ 2 * m * DZ := by
      have := Nat.mul_le_mul_right DZ hRm
      have := Nat.mul_le_mul_right DZ hDm
      have : 2 * m * DZ = m * DZ + m * DZ := by ring
      omega
    omega
  -- agreement polynomials
  have hMd : (hexp Hs x₀).natDegree ≤ m := hexp_natDegree_le Hs x₀
  have hNd : ∀ b, ((hexp Hs x₀).coeff b).natDegree ≤ D := hexp_coeff_natDegree_le hHsX x₀
  set Φ : Fin n → F[X][X] := fun i ↦ agreePoly Hs x₀ D m q k (α i) (wZ u i ^ q) with hΦ
  set I := univ.filter fun i ↦ R ∣ Φ i with hI
  have hIc : n - e ≤ I.card := by
    refine card_ge_of_double_count TR' (fun z ↦ univ.filter fun i ↦
      (P z).eval (α i) = (wZ u i).eval z) (n - e) Nb
      (fun z hz ↦ hPag z (mem_filter.mp (mem_filter.mp (mem_filter.mp
        (mem_filter.mp hz).1).1).1).1) I (fun i hi ↦ ?_) hTR'c
    have hRΦ : ¬ R ∣ Φ i := by simpa [hI] using hi
    have hΦZ : CDeg ((2 * K - 1) * DZ + q * (l - 1)) (Φ i) :=
      agreePoly_cdeg Hs x₀ D m q k hq1 (hg_cdeg hHsZ x₀) (α i) (wZ u i ^ q)
        ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_wZ_le u i)))
    have hΦT : (Φ i).natDegree ≤ (2 * K - 1) * m + 1 :=
      agreePoly_natDegree_le Hs x₀ D m q k hq1 (fun a b ↦ hg_natDegree_le Hs x₀ a b) (α i) _
    have hsub : (TR'.filter fun z ↦ i ∈ univ.filter fun i ↦ (P z).eval (α i) = (wZ u i).eval z) ⊆
        TR'.filter fun z ↦ evTZ (t z) z R = 0 ∧ evTZ (t z) z (Φ i) = 0 := by
      intro z hz
      have hz' := mem_filter.mp hz
      have hzR' := mem_filter.mp hz'.1
      have hzR := mem_filter.mp hzR'.1
      have hzH := mem_filter.mp hzR.1
      have hzT := (mem_filter.mp hzH.1).1
      refine mem_filter.mpr ⟨hz'.1, hzR.2, ?_⟩
      have hag : (P z).eval (α i) = (wZ u i).eval z := by simpa using hz'.2
      have hev := agree_eval p e' Hs x₀ D m k hm1 hMd hNd z (P z) (hPdeg z hzT)
        (hroot z hzR.1) hzR'.2 (α i) (wZ u i ^ q)
      rw [hΦ]
      simp only at hev ⊢
      rw [hev]
      simp only [eval_pow, hag, hq, sub_self, mul_zero]
    have h1 := card_common_root_irred hRirr hR1 hRΦ hRZ hΦZ
      (TR'.filter fun z ↦ evTZ (t z) z R = 0 ∧ evTZ (t z) z (Φ i) = 0) t
      fun z hz ↦ (mem_filter.mp hz).2
    refine (card_le_card hsub).trans (h1.trans ?_)
    have h2 := Nat.mul_le_mul_right ((2 * K - 1) * DZ + q * (l - 1)) hRm
    have h3 := Nat.mul_le_mul_right DZ hΦT
    rw [hNbdef]
    omega
  obtain ⟨P', hP'deg, hP'⟩ := interp_of_agree p e' Hs x₀ D m k hk α hα (wZ u) hRirr hR1 hRD I
    (by omega) fun i hi ↦ (mem_filter.mp hi).2
  exact ⟨P', hP'deg, I, hIc, hP'⟩

end Core2

section Params

open Polynomial

-- Pairing `j ↔ B - j`: the weighted monomials of `(1, k)`-degree `≤ D` with `Y`-degree `≤ B`.
private theorem two_mul_card_monomials_ge {D B k : ℕ} (hkB : k * B ≤ D) :
    (B + 1) * (D + 2) ≤
      2 * ((range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + k * ij.2 ≤ D).card := by
  classical
  have hcard : ((range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + k * ij.2 ≤ D).card
      = ∑ j ∈ range (B + 1), (D + 1 - k * j) := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : k * j ≤ D :=
      le_trans (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hj))) hkB
    rw [← card_filter]
    have : (range (D + 1)).filter (fun i ↦ i + k * j ≤ D) = range (D + 1 - k * j) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  rw [hcard, two_mul]
  conv_rhs => arg 2; rw [← sum_range_reflect]
  rw [← sum_add_distrib]
  calc (B + 1) * (D + 2) = ∑ _j ∈ range (B + 1), (D + 2) := by
        rw [sum_const, card_range, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjB := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h1 : k * j + k * (B + 1 - 1 - j) = k * B := by
        rw [← mul_add]; congr 1; omega
      omega

-- The interpolation count for the chosen parameters.
private theorem gs_count_of_params {n k l r t : ℕ} (hk : 1 ≤ k) (htr : 1 ≤ t * r)
    (h : (3 * r + 4) * k * n ≤ 3 * t ^ 2 * r) :
    n * (r * (r + 1) / 2) * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1) +
        (l - 1) * ((t * r - 1) / k) + 1) <
      ((range (t * r - 1 + 1) ×ˢ range ((t * r - 1) / k + 1)).filter fun ij : ℕ × ℕ ↦
        ij.1 + k * ij.2 ≤ t * r - 1).card * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1) + 1) := by
  set D := t * r - 1 with hD
  set B := D / k with hB
  set DZ := 3 * (l - 1) * B * (r + 1) with hDZ
  set M := ((range (D + 1) ×ˢ range (B + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 + k * ij.2 ≤ D).card
  have hkB : k * B ≤ D := Nat.mul_div_le D k
  have hM := two_mul_card_monomials_ge hkB
  have hBk : D + 1 ≤ k * (B + 1) := by
    have := Nat.lt_mul_div_succ D (show 0 < k by omega)
    rw [hB]; linarith
  have hD1 : D + 1 = t * r := by omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at htr)
  have hhalf : 2 * (r * (r + 1) / 2) ≤ r * (r + 1) := Nat.mul_div_le _ _
  -- the key inequality, multiplied by `2 k r`
  have hX : 3 * (r + 1) * ((l - 1) * B) ≤ DZ + 1 := by rw [hDZ]; nlinarith
  have h1 : 3 * k * n * (r + 1) * (DZ + (l - 1) * B + 1) ≤ 3 * t ^ 2 * r * (DZ + 1) := by
    have : 3 * (r + 1) * (DZ + (l - 1) * B + 1) ≤ (3 * r + 4) * (DZ + 1) := by nlinarith
    calc 3 * k * n * (r + 1) * (DZ + (l - 1) * B + 1)
        = k * n * (3 * (r + 1) * (DZ + (l - 1) * B + 1)) := by ring
      _ ≤ k * n * ((3 * r + 4) * (DZ + 1)) := Nat.mul_le_mul_left _ this
      _ = (3 * r + 4) * k * n * (DZ + 1) := by ring
      _ ≤ 3 * t ^ 2 * r * (DZ + 1) := Nat.mul_le_mul_right _ h
  -- compare
  have h2 : 2 * k * M * (DZ + 1) ≥ t * r * (t * r + 1) * (DZ + 1) := by
    have : k * ((B + 1) * (D + 2)) ≥ (D + 1) * (D + 2) := by
      calc k * ((B + 1) * (D + 2)) = (k * (B + 1)) * (D + 2) := by ring
        _ ≥ (D + 1) * (D + 2) := Nat.mul_le_mul_right _ hBk
    have h3 : 2 * k * M ≥ (D + 1) * (D + 2) := by
      calc 2 * k * M = k * (2 * M) := by ring
        _ ≥ k * ((B + 1) * (D + 2)) := Nat.mul_le_mul_left _ hM
        _ ≥ _ := this
    have hD2 : D + 2 = t * r + 1 := by omega
    rw [hD1, hD2] at h3
    exact Nat.mul_le_mul_right _ h3
  by_contra hcon
  push Not at hcon
  have h4 : 2 * k * M * (DZ + 1) ≤ 2 * k * (n * (r * (r + 1) / 2) * (DZ + (l - 1) * B + 1)) := by
    calc 2 * k * M * (DZ + 1) = 2 * k * (M * (DZ + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcon
  have h5 : 2 * k * (n * (r * (r + 1) / 2) * (DZ + (l - 1) * B + 1)) ≤
      k * n * (r * (r + 1)) * (DZ + (l - 1) * B + 1) := by
    calc 2 * k * (n * (r * (r + 1) / 2) * (DZ + (l - 1) * B + 1))
        = k * n * (2 * (r * (r + 1) / 2)) * (DZ + (l - 1) * B + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhalf)
  have h6 : 3 * r * (k * n * (r * (r + 1)) * (DZ + (l - 1) * B + 1)) ≤
      r * r * (3 * t ^ 2 * r * (DZ + 1)) := by
    calc 3 * r * (k * n * (r * (r + 1)) * (DZ + (l - 1) * B + 1))
        = r * r * (3 * k * n * (r + 1) * (DZ + (l - 1) * B + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h7 : 3 * r * (t * r * (t * r + 1) * (DZ + 1)) > r * r * (3 * t ^ 2 * r * (DZ + 1)) := by
    have : t * r * (t * r + 1) > t * r * (t * r) := by
      have := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (t * r)) (show 0 < t * r by omega)
      linarith
    have hDZ1 : 0 < DZ + 1 := Nat.succ_pos _
    calc 3 * r * (t * r * (t * r + 1) * (DZ + 1)) > 3 * r * (t * r * (t * r) * (DZ + 1)) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          exact Nat.mul_lt_mul_of_pos_right this hDZ1
      _ = r * r * (3 * t ^ 2 * r * (DZ + 1)) := by ring
  have h8 := Nat.mul_le_mul_left (3 * r) (le_trans h2 (le_trans h4 h5))
  omega

-- Numeric bound for the leading term of the count.
private theorem need_T1_num (L1 n s v w u : ℝ) (hL1 : 0 ≤ L1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hv0 : 0 ≤ v)
    (hv : v ≤ 2.05 * (43 / 60)) (hw0 : 0 ≤ w) (hw : w ≤ 46 / 60) (hu0 : 0 ≤ u) (hu20 : u ≤ 1 / 20) :
    2688 * L1 * n ^ 2 * s ^ 6 * v ^ 3 * w * u ^ 3 ≤ 0.817 * L1 * (n ^ 2 * s ^ 4) := by
  have hs4 : s ^ 6 ≤ s ^ 4 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hu3 : u ^ 3 ≤ (1 / 20) ^ 3 := pow_le_pow_left₀ hu0 hu20 3
  have hv3 : v ^ 3 ≤ (2.05 * (43 / 60)) ^ 3 := pow_le_pow_left₀ hv0 hv 3
  calc 2688 * L1 * n ^ 2 * s ^ 6 * v ^ 3 * w * u ^ 3
      ≤ 2688 * L1 * n ^ 2 * s ^ 4 * (2.05 * (43 / 60)) ^ 3 * (46 / 60) * (1 / 20) ^ 3 := by
        gcongr
    _ = (2688 * (2.05 * (43 / 60)) ^ 3 * (46 / 60) * (1 / 20) ^ 3) * (L1 * (n ^ 2 * s ^ 4)) := by
        ring
    _ ≤ 0.817 * (L1 * (n ^ 2 * s ^ 4)) := by gcongr; norm_num
    _ = _ := by ring

-- Numeric bound for the `n * B ^ 2 * (l - 1)` term of the count.
private theorem need_T2_num (L1 n s v u : ℝ) (hL1 : 0 ≤ L1) (hn : 1 ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hv0 : 0 ≤ v) (hv : v ≤ 2.05 * (43 / 60)) (hu0 : 0 ≤ u) (hu20 : u ≤ 1 / 20) :
    128 * L1 * n * s ^ 5 * v ^ 2 * u ^ 5 ≤ 0.001 * L1 * (n ^ 2 * s ^ 4) := by
  have hs5 : s ^ 5 ≤ s ^ 4 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hu5 : u ^ 5 ≤ (1 / 20) ^ 5 := pow_le_pow_left₀ hu0 hu20 5
  have hv2 : v ^ 2 ≤ (2.05 * (43 / 60)) ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have hnn : n ≤ n ^ 2 := by nlinarith
  calc 128 * L1 * n * s ^ 5 * v ^ 2 * u ^ 5
      ≤ 128 * L1 * n ^ 2 * s ^ 4 * (2.05 * (43 / 60)) ^ 2 * (1 / 20) ^ 5 := by gcongr
    _ = (128 * (2.05 * (43 / 60)) ^ 2 * (1 / 20) ^ 5) * (L1 * (n ^ 2 * s ^ 4)) := by ring
    _ ≤ 0.001 * (L1 * (n ^ 2 * s ^ 4)) := by gcongr; norm_num
    _ = _ := by ring

-- Numeric bound for the `2 * B * (t * r - 1)` term of the count.
private theorem need_T3_num (L1 n s v w u t : ℝ) (hL1 : 1 ≤ L1) (hn : 1 ≤ n) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (hv0 : 0 ≤ v) (hv : v ≤ 2.05 * (43 / 60)) (hw0 : 0 ≤ w) (hw : w ≤ 43 / 60) (hu0 : 0 ≤ u)
    (hu20 : u ≤ 1 / 20) (ht : t ≤ 2.05 * s * n) :
    256 * t * s ^ 6 * v * w * u ^ 5 ≤ 0.001 * L1 * (n ^ 2 * s ^ 4) := by
  have hs7 : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hu5 : u ^ 5 ≤ (1 / 20) ^ 5 := pow_le_pow_left₀ hu0 hu20 5
  have hnn : n ≤ n ^ 2 := by nlinarith
  have h1 : n * s ^ 7 ≤ n ^ 2 * s ^ 4 := by
    have : 0 ≤ s ^ 7 := by positivity
    have : 0 ≤ s ^ 4 := by positivity
    nlinarith
  calc 256 * t * s ^ 6 * v * w * u ^ 5
      ≤ 256 * (2.05 * s * n) * s ^ 6 * (2.05 * (43 / 60)) * (43 / 60) * (1 / 20) ^ 5 := by gcongr
    _ = (256 * 2.05 * (2.05 * (43 / 60)) * (43 / 60) * (1 / 20) ^ 5) * (n * s ^ 7) := by ring
    _ ≤ (256 * 2.05 * (2.05 * (43 / 60)) * (43 / 60) * (1 / 20) ^ 5) * (n ^ 2 * s ^ 4) := by
        gcongr
    _ ≤ 0.001 * (1 * (n ^ 2 * s ^ 4)) := by rw [one_mul]; gcongr; norm_num
    _ ≤ 0.001 * (L1 * (n ^ 2 * s ^ 4)) := by gcongr
    _ = _ := by ring

-- Elementary consequences of the parameter choices.
private theorem need_prelim {n k r t B : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {s m : ℝ} (hs : s = Real.sqrt ((k : ℝ) / (n : ℝ))) (hm0 : 0 < m) (hms : m ≤ s / 20)
    (hr : (r : ℝ) ≤ 2 * s / (3 * m) + 1) (ht : (t : ℝ) ≤ (s + m) * n + 1)
    (hBk : (B : ℝ) * k ≤ t * r) :
    0 < s ∧ s ≤ 1 ∧ (k : ℝ) = s ^ 2 * n ∧ (r : ℝ) * (m / s) ≤ 43 / 60 ∧
      ((r : ℝ) + 1) * (m / s) ≤ 46 / 60 ∧ (t : ℝ) ≤ 2.05 * s * n ∧
      (B : ℝ) * s * (m / s) ≤ 2.05 * (43 / 60) := by
  have hn : 1 ≤ n := le_trans hk hkn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
  have hs2 : (k : ℝ) = s ^ 2 * n := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]
    rw [div_le_one (by positivity)]; exact_mod_cast hkn
  set u := m / s with hu
  have hu0 : 0 < u := by positivity
  have hu20 : u ≤ 1 / 20 := by rw [hu, div_le_iff₀ hs0]; linarith
  have hmu : m = u * s := by rw [hu]; field_simp
  have hru : (r : ℝ) * u ≤ 43 / 60 := by
    have h1 : (r : ℝ) * m ≤ 2 * s / 3 + m := by
      have := mul_le_mul_of_nonneg_right hr hm0.le
      rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc] at this
      rwa [show 3 * m = m * 3 by ring, ← div_div, div_self hm0.ne', one_div,
        ← div_eq_mul_inv] at this
    rw [hmu] at h1
    have : (r : ℝ) * u * s ≤ 43 / 60 * s := by nlinarith
    exact le_of_mul_le_mul_right this hs0
  have hr1u : ((r : ℝ) + 1) * u ≤ 46 / 60 := by nlinarith
  have htn : (t : ℝ) ≤ 2.05 * s * n := by
    have : (1 : ℝ) ≤ s ^ 2 * n := hs2 ▸ hkR
    nlinarith
  have hbsu : (B : ℝ) * s * u ≤ 2.05 * (43 / 60) := by
    have h1 : (B : ℝ) * (s ^ 2 * n) ≤ 2.05 * s * n * r := by
      rw [← hs2]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have h2 : (B : ℝ) * s ≤ 2.05 * r := by
      have hsn : 0 < s * n := by positivity
      have : (B : ℝ) * s * (s * n) ≤ 2.05 * r * (s * n) := by nlinarith
      exact le_of_mul_le_mul_right this hsn
    calc (B : ℝ) * s * u ≤ 2.05 * r * u := by gcongr
      _ = 2.05 * (r * u) := by ring
      _ ≤ 2.05 * (43 / 60) := by gcongr
  exact ⟨hs0, hs1, hs2, hru, hr1u, htn, hbsu⟩

-- The count is at most three dominant terms.
private theorem need_hsum (k n b DZ L1 Dr tr : ℝ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hDZ : 0 ≤ DZ) (hDr : Dr ≤ tr) :
    DZ + (2 * (2 * k - 1) * n * b ^ 2 * DZ + n * b ^ 2 * L1 + n * b * DZ + 2 * b ^ 2 * DZ +
      b * DZ) + 2 * b * Dr ≤ 7 * k * n * b ^ 2 * DZ + n * b ^ 2 * L1 + 2 * b * tr := by
  have hb2 : b ≤ b ^ 2 := by nlinarith
  have hnb : 1 ≤ n * b ^ 2 := by nlinarith
  have h1 : DZ ≤ n * b ^ 2 * DZ := le_mul_of_one_le_left hDZ hnb
  have h2 : n * b * DZ ≤ n * b ^ 2 * DZ := by
    have : n * b ≤ n * b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hDZ
  have h3 : b ^ 2 * DZ ≤ n * b ^ 2 * DZ := by
    have : b ^ 2 ≤ n * b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hDZ
  have h4 : b * DZ ≤ n * b ^ 2 * DZ := by
    have : b ≤ n * b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hDZ
  have h5 : 2 * b * Dr ≤ 2 * b * tr := by
    have : 0 ≤ 2 * b := by linarith
    exact mul_le_mul_of_nonneg_left hDr this
  have hP : 0 ≤ n * b ^ 2 * DZ := by positivity
  have h6 : 3 * (n * b ^ 2 * DZ) ≤ 3 * k * (n * b ^ 2 * DZ) := by nlinarith
  nlinarith

-- The leading term of the count against the threshold.
private theorem need_T1 (k n b r L1 s u m : ℝ) (hL1 : 0 ≤ L1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs2 : k = s ^ 2 * n) (hmu : m = u * s) (hb0 : 0 ≤ b) (hr0 : 0 ≤ r) (hu0 : 0 ≤ u)
    (hu20 : u ≤ 1 / 20) (hbsu : b * s * u ≤ 2.05 * (43 / 60)) (hr1u : (r + 1) * u ≤ 46 / 60) :
    7 * k * n * b ^ 2 * (3 * L1 * b * (r + 1)) * (2 * m) ^ 7 ≤ 0.817 * L1 * k ^ 2 := by
  subst hs2 hmu
  calc 7 * (s ^ 2 * n) * n * b ^ 2 * (3 * L1 * b * (r + 1)) * (2 * (u * s)) ^ 7
      = 2688 * L1 * n ^ 2 * s ^ 6 * (b * s * u) ^ 3 * ((r + 1) * u) * u ^ 3 := by ring
    _ ≤ 0.817 * L1 * (n ^ 2 * s ^ 4) :=
        need_T1_num L1 n s (b * s * u) ((r + 1) * u) u hL1 hs0 hs1 (by positivity) hbsu
          (by positivity) hr1u hu0 hu20
    _ = 0.817 * L1 * (s ^ 2 * n) ^ 2 := by ring

-- The `n * B ^ 2 * (l - 1)` term of the count against the threshold.
private theorem need_T2 (k n b L1 s u m : ℝ) (hL1 : 0 ≤ L1) (hn : 1 ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs2 : k = s ^ 2 * n) (hmu : m = u * s) (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hu20 : u ≤ 1 / 20)
    (hbsu : b * s * u ≤ 2.05 * (43 / 60)) :
    n * b ^ 2 * L1 * (2 * m) ^ 7 ≤ 0.001 * L1 * k ^ 2 := by
  subst hs2 hmu
  calc n * b ^ 2 * L1 * (2 * (u * s)) ^ 7 = 128 * L1 * n * s ^ 5 * (b * s * u) ^ 2 * u ^ 5 := by
        ring
    _ ≤ 0.001 * L1 * (n ^ 2 * s ^ 4) :=
        need_T2_num L1 n s (b * s * u) u hL1 hn hs0 hs1 (by positivity) hbsu hu0 hu20
    _ = 0.001 * L1 * (s ^ 2 * n) ^ 2 := by ring

-- The `2 * B * (t * r - 1)` term of the count against the threshold.
private theorem need_T3 (k n b r L1 s u m t : ℝ) (hL1 : 1 ≤ L1) (hn : 1 ≤ n) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hs2 : k = s ^ 2 * n) (hmu : m = u * s) (hb0 : 0 ≤ b) (hr0 : 0 ≤ r)
    (hu0 : 0 ≤ u) (hu20 : u ≤ 1 / 20) (hbsu : b * s * u ≤ 2.05 * (43 / 60))
    (hru : r * u ≤ 43 / 60) (ht : t ≤ 2.05 * s * n) :
    2 * b * (t * r) * (2 * m) ^ 7 ≤ 0.001 * L1 * k ^ 2 := by
  subst hs2 hmu
  calc 2 * b * (t * r) * (2 * (u * s)) ^ 7 = 256 * t * s ^ 6 * (b * s * u) * (r * u) * u ^ 5 := by
        ring
    _ ≤ 0.001 * L1 * (n ^ 2 * s ^ 4) :=
        need_T3_num L1 n s (b * s * u) (r * u) u t hL1 hn hs0 hs1 (by positivity) hbsu
          (by positivity) hru hu0 hu20 ht
    _ = 0.001 * L1 * (s ^ 2 * n) ^ 2 := by ring

-- The count bound over the reals, with the parameters as real variables.
private theorem need_real (k n b r t L1 s u m Dr K : ℝ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hL : 1 ≤ L1)
    (hb : b = 0 ∨ 1 ≤ b) (hr0 : 0 ≤ r) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hs2 : k = s ^ 2 * n) (hu0 : 0 < u) (hu20 : u ≤ 1 / 20) (hmu : m = u * s)
    (hru : r * u ≤ 43 / 60) (hr1u : (r + 1) * u ≤ 46 / 60) (htn : t ≤ 2.05 * s * n)
    (hbsu : b * s * u ≤ 2.05 * (43 / 60)) (hDr : Dr ≤ t * r) (hK : K = 2 * k - 1) :
    (3 * L1 * b * (r + 1) + (2 * K * n * b ^ 2 * (3 * L1 * b * (r + 1)) + n * b ^ 2 * L1 +
      n * b * (3 * L1 * b * (r + 1)) + 2 * b ^ 2 * (3 * L1 * b * (r + 1)) +
      b * (3 * L1 * b * (r + 1))) + 2 * b * Dr) * (2 * m) ^ 7 ≤ L1 * k ^ 2 := by
  subst hK
  have h0 : 0 ≤ L1 * k ^ 2 := by positivity
  rcases hb with rfl | hb1
  · linarith
  have hb0 : 0 ≤ b := by linarith
  have hDZ0 : 0 ≤ 3 * L1 * b * (r + 1) := by positivity
  have hsum := need_hsum k n b (3 * L1 * b * (r + 1)) L1 Dr (t * r) hk hn hb1 hDZ0 hDr
  have T1 := need_T1 k n b r L1 s u m (by positivity) hs0.le hs1 hs2 hmu hb0 hr0 hu0.le hu20
    hbsu hr1u
  have T2 := need_T2 k n b L1 s u m (by positivity) hn hs0.le hs1 hs2 hmu hb0 hu0.le hu20 hbsu
  have T3 := need_T3 k n b r L1 s u m t hL hn hs0.le hs1 hs2 hmu hb0 hr0 hu0.le hu20 hbsu hru
    htn
  calc _ ≤ (7 * k * n * b ^ 2 * (3 * L1 * b * (r + 1)) + n * b ^ 2 * L1 + 2 * b * (t * r)) *
        (2 * m) ^ 7 := mul_le_mul_of_nonneg_right hsum (by rw [hmu]; positivity)
    _ = 7 * k * n * b ^ 2 * (3 * L1 * b * (r + 1)) * (2 * m) ^ 7 +
        n * b ^ 2 * L1 * (2 * m) ^ 7 + 2 * b * (t * r) * (2 * m) ^ 7 := by ring
    _ ≤ 0.817 * L1 * k ^ 2 + 0.001 * L1 * k ^ 2 + 0.001 * L1 * k ^ 2 :=
        add_le_add (add_le_add T1 T2) T3
    _ ≤ L1 * k ^ 2 := by linarith

-- The count bound with the parameters as natural-number variables.
private theorem need_le_core {n k l r t B D L K : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l)
    (hL : L = l - 1) (hK : K = 2 * k - 1) (hD : D ≤ t * r) (hBk : B * k ≤ t * r)
    {s m : ℝ} (hs : s = Real.sqrt ((k : ℝ) / (n : ℝ))) (hm0 : 0 < m) (hms : m ≤ s / 20)
    (hr : (r : ℝ) ≤ 2 * s / (3 * m) + 1) (ht : (t : ℝ) ≤ (s + m) * n + 1) :
    ((3 * L * B * (r + 1) + (2 * K * n * B ^ 2 * (3 * L * B * (r + 1)) + n * B ^ 2 * L +
        n * B * (3 * L * B * (r + 1)) + 2 * B ^ 2 * (3 * L * B * (r + 1)) +
        B * (3 * L * B * (r + 1))) + 2 * B * D : ℕ) : ℝ) ≤
      ((l : ℝ) - 1) * (k : ℝ) ^ 2 / (2 * m) ^ 7 := by
  have hBkR : (B : ℝ) * k ≤ t * r := by exact_mod_cast hBk
  obtain ⟨hs0, hs1, hs2, hru, hr1u, htn, hbsu⟩ :=
    need_prelim hk hkn hs hm0 hms hr ht hBkR
  have hLR : (L : ℝ) = (l : ℝ) - 1 := by subst hL; rw [Nat.cast_sub (by omega)]; simp
  have hKR : (K : ℝ) = 2 * (k : ℝ) - 1 := by
    subst hK; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hDR : (D : ℝ) ≤ t * r := by exact_mod_cast hD
  have hL1 : (1 : ℝ) ≤ L := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    rw [hLR]; linarith
  have hb : (B : ℝ) = 0 ∨ 1 ≤ (B : ℝ) := by
    rcases Nat.eq_zero_or_pos B with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hk hkn
  have hu20 : m / s ≤ 1 / 20 := by rw [div_le_iff₀ hs0]; linarith
  have hmu : m = m / s * s := by field_simp
  rw [le_div_iff₀ (by positivity), ← hLR]
  refine Eq.trans_le ?_ (need_real k n B r t L s (m / s) m D K hkR hnR hL1 hb (Nat.cast_nonneg _)
    hs0 hs1 hs2 (by positivity) hu20 hmu hru hr1u htn hbsu hDR hKR)
  push_cast
  ring

-- The count bound for the chosen parameters, against the threshold of the statement.
private theorem need_le_of_params {n k l r t : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 2 ≤ l)
    {s m : ℝ} (hs : s = Real.sqrt ((k : ℝ) / (n : ℝ))) (hm0 : 0 < m) (hms : m ≤ s / 20)
    (hr : (r : ℝ) ≤ 2 * s / (3 * m) + 1) (ht : (t : ℝ) ≤ (s + m) * n + 1) :
    ((3 * (l - 1) * ((t * r - 1) / k) * (r + 1) +
      (2 * (2 * k - 1) * n * ((t * r - 1) / k) ^ 2 * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1)) +
        n * ((t * r - 1) / k) ^ 2 * (l - 1) +
        n * ((t * r - 1) / k) * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1)) +
        2 * ((t * r - 1) / k) ^ 2 * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1)) +
        ((t * r - 1) / k) * (3 * (l - 1) * ((t * r - 1) / k) * (r + 1))) +
      2 * ((t * r - 1) / k) * (t * r - 1) : ℕ) : ℝ) ≤
      ((l : ℝ) - 1) * (k : ℝ) ^ 2 / (2 * m) ^ 7 :=
  need_le_core (B := (t * r - 1) / k) (D := t * r - 1) (L := l - 1) (K := 2 * k - 1) hk hkn hl
    rfl rfl (Nat.sub_le _ _) (le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) hs hm0 hms hr ht

end Params

section ParamsHyp

-- The real-number part of the interpolation count.
private theorem gs_hyp_of_params {n k r t : ℕ} {s m : ℝ} (hn : 0 < n) (hk : 1 ≤ k)
    (hs : s = Real.sqrt ((k : ℝ) / (n : ℝ))) (hm0 : 0 < m)
    (hr : 2 * s / (3 * m) ≤ r) (ht : (s + m) * n ≤ t) :
    (3 * r + 4) * k * n ≤ 3 * t ^ 2 * r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 * n = k := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  have h3mr : 2 * s ≤ 3 * m * r := by
    rw [div_le_iff₀ (by positivity)] at hr; linarith
  have ht0 : 0 ≤ (s + m) * n := by positivity
  have ht2 : ((s + m) * n) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key : ((3 * r + 4) * k * n : ℝ) ≤ 3 * t ^ 2 * r := by
    have h1 : 3 * ((s + m) * n) ^ 2 * r ≤ 3 * (t : ℝ) ^ 2 * r := by gcongr
    have h2 : 2 * s * n ^ 2 * (2 * s) ≤ 2 * s * n ^ 2 * (3 * m * r) := by gcongr
    have h3 : 0 ≤ m ^ 2 * n ^ 2 * r := by positivity
    rw [← hs2]
    nlinarith
  exact_mod_cast key

end ParamsHyp

section Cores

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

-- One word: the curve is constant and any good scalar's codeword works.
private theorem johnson_one {n k e : ℕ} (α : Fin n → F) (hk : 1 ≤ k) (u : Fin 1 → Fin n → F)
    (T : Finset F) (hTne : T.Nonempty) (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin 1, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ P : (RatFunc F)[X], P.natDegree < k ∧ ∃ S : Finset (Fin n), n - e ≤ S.card ∧
      ∀ i ∈ S, P.eval (algebraMap F[X] (RatFunc F) (C (α i))) =
        algebraMap F[X] (RatFunc F) (wZ u i) := by
  classical
  obtain ⟨z, hz⟩ := hTne
  obtain ⟨P0, hP0, hag⟩ := exists_good_poly hk u (hgood z hz)
  have hw : ∀ i, wZ u i = C (u 0 i) := fun i ↦ by simp [wZ]
  refine ⟨P0.map (algebraMap F (RatFunc F)), lt_of_le_of_lt natDegree_map_le hP0, _, hag,
    fun i hi ↦ ?_⟩
  have hi' : P0.eval (α i) = (wZ u i).eval z := by simpa using hi
  rw [hw, eval_C] at hi'
  have hφC : ∀ c : F, algebraMap F[X] (RatFunc F) (C c) = algebraMap F (RatFunc F) c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hw, hφC, hφC, eval_map, eval₂_hom, hi']

-- Johnson regime over `F(Z)`: the curve word is within `e` of the code over the field `F(Z)`.
private theorem johnson_closeK [Finite F] {n k l e : ℕ} (α : Fin n → F)
    (hα : Function.Injective α) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l)
    (u : Fin l → Fin n → F) (η : ℝ) (hη : 0 < η)
    (he : (e : ℝ) ≤ (1 - Real.sqrt ((k : ℝ) / (n : ℝ)) - η) * (n : ℝ)) (T : Finset F)
    (hT : ((l : ℝ) - 1) * (k : ℝ) ^ 2 /
      (2 * min η (Real.sqrt ((k : ℝ) / (n : ℝ)) / 20)) ^ 7 < (T.card : ℝ))
    (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ P : (RatFunc F)[X], P.natDegree < k ∧ ∃ S : Finset (Fin n), n - e ≤ S.card ∧
      ∀ i ∈ S, P.eval (algebraMap F[X] (RatFunc F) (C (α i))) =
        algebraMap F[X] (RatFunc F) (wZ u i) := by
  classical
  set s := Real.sqrt ((k : ℝ) / (n : ℝ)) with hs
  set m := min η (s / 20) with hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hm0 : 0 < m := lt_min hη (by positivity)
  have hms : m ≤ s / 20 := min_le_right _ _
  have hmη : m ≤ η := min_le_left _ _
  have hsn : (k : ℝ) ≤ s * n := by
    have h1 : (s * n) ^ 2 = k * n := by
      rw [mul_pow, hs, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, pow_two,
        ← mul_assoc, mul_div_assoc, div_self hnR.ne', mul_one]
    have h2 : (k : ℝ) * k ≤ k * n := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      nlinarith
    nlinarith [sq_nonneg (s * n - k), mul_pos hs0 hnR]
  have heR : (e : ℝ) + (s + m) * n ≤ n := by nlinarith
  have hen : e ≤ n := by
    have : (e : ℝ) ≤ n := by nlinarith [mul_pos (add_pos hs0 hm0) hnR]
    exact_mod_cast this
  set t := ⌈(s + m) * n⌉₊ with ht
  have htn : t ≤ n - e := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_sub hen]
    linarith
  have hkt : k ≤ t := by
    have : (k : ℝ) ≤ t := le_trans hsn (le_trans (by nlinarith) (Nat.le_ceil _))
    exact_mod_cast this
  have hke : k ≤ n - e := le_trans hkt htn
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · obtain rfl : l = 1 := by omega
    exact johnson_one α hk u T (Finset.card_pos.mp (by
      have : (0 : ℝ) < T.card := lt_of_le_of_lt (by simp) hT
      exact_mod_cast this)) hgood
  set r := ⌈2 * s / (3 * m)⌉₊ with hr
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have htr : 1 ≤ t * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hcount := gs_count_of_params (n := n) (l := l) hk htr
    (gs_hyp_of_params hn hk hs hm0 (Nat.le_ceil _) (Nat.le_ceil _))
  have hneed := need_le_of_params (n := n) (l := l) (r := r) (t := t) hk hkn hl2 hs hm0 hms
    (Nat.ceil_lt_add_one (by positivity)).le (Nat.ceil_lt_add_one (by positivity)).le
  refine johnson_core α hα hk hke u r (t * r - 1) ((t * r - 1) / k)
    (3 * (l - 1) * ((t * r - 1) / k) * (r + 1)) ?_ hcount T ?_ hgood
  · have : t * r ≤ (n - e) * r := Nat.mul_le_mul_right _ htn
    omega
  · have h1 := lt_of_le_of_lt hneed hT
    exact_mod_cast h1

-- Johnson regime.
private theorem ca_johnson [Finite F] {n k l e : ℕ} (α : Fin n → F)
    (hα : Function.Injective α) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l)
    (u : Fin l → Fin n → F) (η : ℝ) (hη : 0 < η)
    (he : (e : ℝ) ≤ (1 - Real.sqrt ((k : ℝ) / (n : ℝ)) - η) * (n : ℝ)) (T : Finset F)
    (hT : ((l : ℝ) - 1) * (k : ℝ) ^ 2 /
      (2 * min η (Real.sqrt ((k : ℝ) / (n : ℝ)) / 20)) ^ 7 < (T.card : ℝ))
    (hgood : ∀ z ∈ T, ∃ v ∈ code α k,
      hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) :
    ∃ S : Finset (Fin n), n - e ≤ S.card ∧
      ∃ c : Fin l → Fin n → F, (∀ r, c r ∈ code α k) ∧ ∀ r, ∀ i ∈ S, u r i = c r i := by
  obtain ⟨P, hP, S, hS, hPS⟩ := johnson_closeK α hα hn hk hkn hl u η hη he T hT hgood
  -- `n - e ≥ k`, since `√ρ ≥ ρ`
  have hke : k ≤ n - e := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set ρ : ℝ := (k : ℝ) / n with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hnR]; exact_mod_cast hkn
    have hs1 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1
    have hsq : ρ ≤ Real.sqrt ρ := by
      have h1 := Real.mul_self_sqrt hρ0
      nlinarith [Real.sqrt_nonneg ρ]
    have hk' : (k : ℝ) = ρ * n := by rw [hρ, div_mul_cancel₀ _ hnR.ne']
    have : (e : ℝ) + k < n := by nlinarith
    have : e + k < n := by exact_mod_cast this
    omega
  obtain ⟨c, hc, hSc⟩ := ca_of_interp hα u S (by omega) P hP hPS
  exact ⟨S, hS, c, hc, hSc⟩

end Cores

/-- **Proximity gaps and correlated agreement for Reed–Solomon codes.** Over a finite field,
let `α` enumerate distinct evaluation points, with positive length `n`, dimension `1 ≤ k ≤ n`,
and rate `ρ = k / n`. For `l ≥ 1` words and a nonnegative relative radius `δ`, let `p` be the
uniform probability that `∑ r, z ^ r * u r` is within relative Hamming distance `δ` of `code α k`.
If either `δ ≤ (1 - ρ) / 2` and `p > (l - 1) * n / |F|`, or there is `η > 0` such that
`δ ≤ 1 - √ρ - η` and `p > (l - 1) * k² / ((2 * min η (√ρ / 20))⁷ * |F|)`, then there is
one common set of at least `(1 - δ) * n` coordinates on which every word agrees with its
respective codeword.

Source: Eli Ben-Sasson, Dan Carmon, Yuval Ishai, Swastik Kopparty, and Shubhangi Saraf,
*Proximity Gaps for Reed–Solomon Codes*, Journal of the ACM 70(5), 2023, Theorem 1.5 with
the error parameters of Theorem 1.2, DOI 10.1145/3614423. The source's degree-bound parameter
`k + 1` is the dimension `k` here: `code α k` uses polynomials of degree strictly less than `k`.
The probability is the cardinality of the proximity event divided by the field cardinality. -/
public theorem correlatedAgreement_of_proximity
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k l : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l)
    (u : Fin l → Fin n → F) (δ : ℝ) (hδ : 0 ≤ δ)
    (hregime :
      let ρ : ℝ := (k : ℝ) / (n : ℝ)
      let p : ℝ :=
        (({z : F | ∃ v : Fin n → F, v ∈ code α k ∧
          (hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v : ℝ) /
            (n : ℝ) ≤ δ} : Set F).ncard : ℝ) / (Fintype.card F : ℝ)
      (δ ≤ (1 - ρ) / 2 ∧ ((l : ℝ) - 1) * (n : ℝ) / (Fintype.card F : ℝ) < p) ∨
        (∃ η : ℝ, 0 < η ∧ δ ≤ 1 - Real.sqrt ρ - η ∧
          ((l : ℝ) - 1) * (k : ℝ) ^ 2 /
            ((2 * min η (Real.sqrt ρ / 20)) ^ 7 * (Fintype.card F : ℝ)) < p)) :
    ∃ S : Finset (Fin n), (1 - δ) * (n : ℝ) ≤ (S.card : ℝ) ∧
      ∃ c : Fin l → Fin n → F, (∀ r, c r ∈ code α k) ∧
        ∀ r, ∀ i ∈ S, u r i = c r i := by
  classical
  set e : ℕ := ⌊δ * n⌋₊ with he
  set T : Finset F := univ.filter (fun z ↦ ∃ v ∈ code α k,
    hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v ≤ e) with hT
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTset : ({z : F | ∃ v : Fin n → F, v ∈ code α k ∧
      (hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v : ℝ) / (n : ℝ) ≤ δ} : Set F)
      = ↑T := by
    ext z
    simp only [Set.mem_ofPred_eq, hT, coe_filter, mem_univ, true_and]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [div_le_iff₀ hnR, he, Nat.le_floor_iff (by positivity)]
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have heδ : (e : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  suffices h : ∃ S : Finset (Fin n), n - e ≤ S.card ∧ ∃ c : Fin l → Fin n → F,
      (∀ r, c r ∈ code α k) ∧ ∀ r, ∀ i ∈ S, u r i = c r i by
    obtain ⟨S, hS, c, hc, hSc⟩ := h
    refine ⟨S, ?_, c, hc, hSc⟩
    have h1 : ((n - e : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hS
    have h2 : (n : ℝ) - e ≤ ((n - e : ℕ) : ℝ) := by
      rcases le_total e n with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (n : ℝ) ≤ e := by exact_mod_cast h
        linarith
    nlinarith
  simp only [hTset, Set.ncard_coe_finset] at hregime
  rcases hregime with ⟨hδρ, hp⟩ | ⟨η, hη, hδη, hp⟩
  · have h2e : 2 * e + k ≤ n := by
      have hk' : (k : ℝ) / n * n = k := div_mul_cancel₀ _ hnR.ne'
      have : (2 * e + k : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hcount : (l - 1) * n < T.card := by
      have h1 : ((l : ℝ) - 1) * n < T.card := (div_lt_div_iff_of_pos_right hq).mp hp
      have h3 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
      have : (((l - 1) * n : ℕ) : ℝ) < T.card := by
        rw [Nat.cast_mul, h3]
        exact h1
      exact_mod_cast this
    exact ca_unique α hα hk h2e u T hcount fun z hz ↦ (mem_filter.mp hz).2
  · refine ca_johnson α hα hn hk hkn hl u η hη ?_ T ?_ fun z hz ↦ (mem_filter.mp hz).2
    · nlinarith
    · rw [← div_div] at hp
      exact (div_lt_div_iff_of_pos_right hq).mp hp

end Cslib.CodingTheory.ReedSolomon
