/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLinearFeasibility
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short rational witnesses for integer linear systems

Let `A` be an integer `m × n` matrix and `b` an integer vector whose entries have absolute value
at most `2 ^ B`. If `A x = b` has a nonnegative real solution, it has a nonnegative rational
solution `q` in which every reduced numerator and denominator has absolute value at most
`n! (m 4 ^ B + 1) ^ n` (`exists_rat_nonneg_mulVec_eq_abs_le`), hence bit length at most
`(n + m + B + 2) ^ 2` (`exists_rat_nonneg_mulVec_eq_size_le`). Here `n` is the number of columns
(variables) and `m` the number of rows (equations).

The proof takes a basic nonnegative solution (`exists_basic_optimal` with the zero objective). On
the support `S` of such a solution the columns of `A` are linearly independent, so the integer
Gram system `AₛᵀAₛ y = Aₛᵀ b`, padded by the identity off `S`, is nonsingular and has the solution
as its unique solution. Cramer's rule writes every coordinate as a quotient of two integer
determinants, and Mathlib's Leibniz bound `Matrix.det_le` bounds each determinant by `n! Hⁿ` when
all entries have absolute value at most `H`. No basis, determinant or bound is assumed.

Source: M. X. Goemans, *Linear Programming*, MIT 18.415/6.854 (1994), §11.2, Theorem 15; the
Gram-system route and the constants here are this file's.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LPBasic

open scoped Matrix
open Matrix

/-! ### The Gram system on a support -/

section Gram

variable {κ ι R : Type*} [Fintype κ] [CommRing R]

/-- The Gram matrix `AᵀA` on the coordinates satisfying `P`, padded by the identity elsewhere. -/
private def gramSupp [DecidableEq ι] (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P] :
    Matrix ι ι R :=
  fun s t ↦ if P s ∧ P t then (Aᵀ * A) s t else if s = t then 1 else 0

/-- The right-hand side `Aᵀ b` on the coordinates satisfying `P`, and `0` elsewhere. -/
private def gramRhs (A : Matrix κ ι R) (b : κ → R) (P : ι → Prop) [DecidablePred P] : ι → R :=
  fun s ↦ if P s then (Aᵀ *ᵥ b) s else 0

private theorem gramSupp_map [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P] :
    (gramSupp A P).map f = gramSupp (A.map f) P := by
  ext s t
  have hm : ((A.map f)ᵀ * A.map f) s t = f ((Aᵀ * A) s t) := by
    rw [← transpose_map, ← Matrix.map_mul, map_apply]
  simp only [gramSupp, map_apply, hm]
  split_ifs <;> simp

private theorem gramRhs_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix κ ι R)
    (b : κ → R) (P : ι → Prop) [DecidablePred P] :
    f ∘ gramRhs A b P = gramRhs (A.map f) (f ∘ b) P := by
  funext s
  have hm : ((A.map f)ᵀ *ᵥ (f ∘ b)) s = f ((Aᵀ *ᵥ b) s) := by
    rw [← transpose_map]
    exact (RingHom.map_mulVec f Aᵀ b s).symm
  simp only [Function.comp_apply, gramRhs, hm]
  split_ifs <;> simp

/-- A solution of `A y = b` vanishing off `P` solves the Gram system. -/
private theorem gramSupp_mulVec [Fintype ι] [DecidableEq ι] (A : Matrix κ ι R) (b : κ → R)
    (P : ι → Prop) [DecidablePred P]
    {y : ι → R} (hy : A *ᵥ y = b) (hP : ∀ t, ¬ P t → y t = 0) :
    gramSupp A P *ᵥ y = gramRhs A b P := by
  funext s
  by_cases hs : P s
  · simp only [gramRhs, hs, ↓reduceIte]
    rw [← hy, mulVec_mulVec]
    simp only [mulVec, dotProduct, gramSupp, hs, true_and]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : P t
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, hP t ht, mul_zero]
  · simp [mulVec, dotProduct, gramSupp, gramRhs, hs, hP s hs]

/-- Over an ordered ring, a kernel vector of the Gram system vanishes off `P` and lies in the
kernel of `A`. -/
private theorem gramSupp_mulVec_eq_zero [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix κ ι R) (P : ι → Prop) [DecidablePred P]
    {v : ι → R}
    (hv : gramSupp A P *ᵥ v = 0) : (∀ t, ¬ P t → v t = 0) ∧ A *ᵥ v = 0 := by
  have hoff : ∀ t, ¬ P t → v t = 0 := by
    intro t ht
    have h := congrFun hv t
    simpa [mulVec, dotProduct, gramSupp, ht] using h
  refine ⟨hoff, ?_⟩
  have hon : ∀ s, P s → ((Aᵀ * A) *ᵥ v) s = 0 := by
    intro s hs
    have h : (gramSupp A P *ᵥ v) s = 0 := by rw [hv]; rfl
    rw [← h]
    simp only [mulVec, dotProduct, gramSupp, hs, true_and]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : P t
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, hoff t ht, mul_zero]
  have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
    have e : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose]
    rw [e]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : P s
    · rw [hon s hs, mul_zero]
    · rw [hoff s hs, zero_mul]
  exact dotProduct_self_eq_zero.mp hdot

end Gram

/-! ### Rational witnesses of polynomial size -/

section Witness

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

omit [Fintype ι] in
/-- Integer entries bounded by `2 ^ B` give Gram entries bounded by `m 4 ^ B`. Only column `s`
of `A` needs the entry bound. -/
private theorem abs_sum_mul_le (A : Matrix κ ι ℤ) (b : κ → ℤ) (B : ℕ) (s : ι)
    (hA : ∀ k, |A k s| ≤ 2 ^ B) (hb : ∀ k, |b k| ≤ 2 ^ B) :
    |∑ k, A k s * b k| ≤ Fintype.card κ * 4 ^ B := by
  calc |∑ k, A k s * b k| ≤ ∑ k, |A k s * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, (4 : ℤ) ^ B := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, show (4 : ℤ) ^ B = 2 ^ B * 2 ^ B by rw [← mul_pow]; norm_num]
        exact mul_le_mul (hA k) (hb k) (abs_nonneg _) (by positivity)
    _ = Fintype.card κ * 4 ^ B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Magnitude bound.** Let `A` be an integer matrix with `n` columns and `m` rows and `b` an
integer vector, all entries of absolute value at most `2 ^ B`. If `A x = b` has a nonnegative real
solution, it has a nonnegative rational solution in which every coordinate, written in lowest
terms, has numerator and denominator of absolute value at most `n! (m 4 ^ B + 1) ^ n`. -/
theorem exists_rat_nonneg_mulVec_eq_abs_le (A : Matrix κ ι ℤ) (b : κ → ℤ) (B : ℕ)
    (hA : ∀ k j, |A k j| ≤ 2 ^ B) (hb : ∀ k, |b k| ≤ 2 ^ B) {x : ι → ℝ} (hx : 0 ≤ x)
    (hAx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun k ↦ (b k : ℝ)) :
    ∃ q : ι → ℚ, 0 ≤ q ∧ (A.map (Int.cast : ℤ → ℚ)) *ᵥ q = (fun k ↦ (b k : ℚ)) ∧
      ∀ j, (q j).num.natAbs ≤
          (Fintype.card ι).factorial * (Fintype.card κ * 4 ^ B + 1) ^ Fintype.card ι ∧
        (q j).den ≤
          (Fintype.card ι).factorial * (Fintype.card κ * 4 ^ B + 1) ^ Fintype.card ι := by
  classical
  set Aq : Matrix κ ι ℚ := A.map (Int.cast : ℤ → ℚ) with hAq
  set bq : κ → ℚ := fun k ↦ (b k : ℚ) with hbq
  have hAr : (Aq.map ((↑) : ℚ → ℝ)) = A.map (Int.cast : ℤ → ℝ) := by
    ext k j
    simp [hAq]
  -- a basic nonnegative solution, which is rational
  obtain ⟨z, hz, hAz, -, hbasic⟩ := exists_basic_optimal (Aq.map ((↑) : ℚ → ℝ)).mulVecLin
    (0 : (ι → ℝ) →ₗ[ℝ] ℝ) (fun k ↦ ((bq k : ℚ) : ℝ)) hx
    (by rw [Matrix.mulVecLin_apply, hAr, hAx]; funext k; simp [hbq]) (fun _ _ _ ↦ le_rfl)
  obtain ⟨q, hqz, hAqq⟩ := hbasic.exists_rat_of_mulVec_eq Aq bq hAz
  have hq0 : 0 ≤ q := fun j ↦ by exact_mod_cast (hqz j ▸ hz j : (0 : ℝ) ≤ q j)
  refine ⟨q, hq0, hAqq, ?_⟩
  -- the Gram system on the support of `q`
  let P : ι → Prop := fun t ↦ q t ≠ 0
  have hPoff : ∀ t, ¬ P t → q t = 0 := fun t ht ↦ not_not.mp ht
  set G : Matrix ι ι ℤ := gramSupp A P with hG
  set c : ι → ℤ := gramRhs A b P with hc
  have hGq : G.map (Int.castRingHom ℚ) = gramSupp Aq P := by
    rw [hG, gramSupp_map]
    rfl
  have hcq : (Int.castRingHom ℚ) ∘ c = gramRhs Aq bq P := by
    rw [hc, gramRhs_map]
    rfl
  have hsys : G.map (Int.castRingHom ℚ) *ᵥ q = (Int.castRingHom ℚ) ∘ c := by
    rw [hGq, hcq]
    exact gramSupp_mulVec Aq bq P hAqq hPoff
  -- the Gram matrix is nonsingular
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨hvoff, hAv⟩ := gramSupp_mulVec_eq_zero A P hv
    apply hv0
    have hd := hbasic (fun j ↦ (v j : ℝ)) (by
      funext k
      have hk := congrFun hAv k
      simp only [mulVec, dotProduct, Pi.zero_apply] at hk
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, map_apply, hAq, Pi.zero_apply]
      have := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at this
      simpa using this) (fun j hj ↦ by
        have hqj : q j = 0 := by
          have : ((q j : ℚ) : ℝ) = 0 := (hqz j).trans hj
          exact_mod_cast this
        simp [hvoff j (not_not.mpr hqj)])
    funext j
    have := congrFun hd j
    simpa using this
  -- Cramer's rule
  have hcramer : ∀ j, ((G.det : ℤ) : ℚ) * q j = (((G.updateCol j c).det : ℤ) : ℚ) := by
    intro j
    have h1 : (G.map (Int.castRingHom ℚ)).cramer ((Int.castRingHom ℚ) ∘ c) =
        (G.map (Int.castRingHom ℚ)).det • q := by
      rw [← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have h2 := congrFun h1 j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, ← map_updateCol] at h2
    have e1 : ((G.det : ℤ) : ℚ) = (G.map (Int.castRingHom ℚ)).det := by rw [Int.cast_det]; rfl
    have e2 : (((G.updateCol j c).det : ℤ) : ℚ) =
        ((G.updateCol j c).map (Int.castRingHom ℚ)).det := by rw [Int.cast_det]; rfl
    rw [e1, e2, h2]
  -- the entry bounds
  set H : ℕ := Fintype.card κ * 4 ^ B + 1 with hH
  have hentry : ∀ s t, |G s t| ≤ (H : ℤ) := by
    intro s t
    simp only [hG, gramSupp, hH]
    split_ifs
    · have h1 : |(Aᵀ * A) s t| ≤ Fintype.card κ * 4 ^ B := by
        rw [Matrix.mul_apply]
        simpa only [transpose_apply] using
          abs_sum_mul_le A (fun k ↦ A k t) B s (fun k ↦ hA k s) (fun k ↦ hA k t)
      push_cast
      linarith
    · rw [abs_one]
      push_cast
      linarith [show (0 : ℤ) ≤ Fintype.card κ * 4 ^ B by positivity]
    · rw [abs_zero]
      positivity
  have hrhs : ∀ s, |c s| ≤ (H : ℤ) := by
    intro s
    simp only [hc, gramRhs, hH]
    split_ifs
    · have := abs_sum_mul_le A b B s (fun k ↦ hA k s) hb
      simp only [mulVec, dotProduct, transpose_apply]
      push_cast
      linarith
    · rw [abs_zero]
      positivity
  set F : ℕ := (Fintype.card ι).factorial * H ^ Fintype.card ι with hF
  have hdetF : |G.det| ≤ (F : ℤ) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) hentry
    simpa [hF, nsmul_eq_mul] using this
  have hnumF : ∀ j, |(G.updateCol j c).det| ≤ (F : ℤ) := by
    intro j
    have := Matrix.det_le (A := G.updateCol j c) (abv := AbsoluteValue.abs) (x := (H : ℤ))
      (fun s t ↦ by
        rw [updateCol_apply]
        split_ifs
        · exact hrhs s
        · exact hentry s t)
    simpa [hF, nsmul_eq_mul] using this
  intro j
  have hqj : q j = Rat.divInt (G.updateCol j c).det G.det := by
    rw [Rat.divInt_eq_div, ← hcramer j]
    field_simp [show ((G.det : ℤ) : ℚ) ≠ 0 by exact_mod_cast hdet]
  constructor
  · by_cases hN : (G.updateCol j c).det = 0
    · rw [hqj, hN]
      simp
    · have hdvd := Rat.num_dvd ((G.updateCol j c).det) hdet
      rw [← hqj] at hdvd
      have h1 : (q j).num.natAbs ≤ ((G.updateCol j c).det).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Int.natAbs_dvd_natAbs.mpr hdvd)
      have h2 : ((G.updateCol j c).det).natAbs ≤ F := by
        have := hnumF j
        rw [Int.abs_eq_natAbs] at this
        exact_mod_cast this
      exact h1.trans h2
  · have hdvd := Rat.den_dvd ((G.updateCol j c).det) G.det
    rw [← hqj] at hdvd
    have h1 : (q j).den ≤ G.det.natAbs := by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) (Int.natAbs_dvd_natAbs.mpr hdvd)
      simpa using this
    have h2 : G.det.natAbs ≤ F := by
      have := hdetF
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    exact h1.trans h2

/-- For natural numbers `n`, `m`, and `B`,
`n! · (m · 4^B + 1)^n ≤ 2^(n · (n + m + 2B))`. -/
theorem factorial_mul_pow_le_two_pow (n m B : ℕ) :
    n.factorial * (m * 4 ^ B + 1) ^ n ≤ 2 ^ (n * (n + m + 2 * B)) := by
  have h1 : n.factorial ≤ (2 ^ n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have h2 : m * 4 ^ B + 1 ≤ 2 ^ (m + 2 * B) := by
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h4 : 1 ≤ 4 ^ B := Nat.one_le_pow _ _ (by norm_num)
    calc m * 4 ^ B + 1 ≤ (m + 1) * 4 ^ B := by nlinarith
      _ ≤ 2 ^ m * 4 ^ B := Nat.mul_le_mul_right _ hm
      _ = 2 ^ (m + 2 * B) := by rw [pow_add, pow_mul]; norm_num
  calc n.factorial * (m * 4 ^ B + 1) ^ n ≤ (2 ^ n) ^ n * (2 ^ (m + 2 * B)) ^ n :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 n)
    _ = 2 ^ (n * (n + m + 2 * B)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

/-- **Polynomial bit length.** Under the hypotheses of `exists_rat_nonneg_mulVec_eq_abs_le`, with
`n` columns and `m` rows, there is a nonnegative rational solution in which every reduced
numerator (in absolute value) and every denominator has at most `(n + m + B + 2) ^ 2` bits. -/
theorem exists_rat_nonneg_mulVec_eq_size_le (A : Matrix κ ι ℤ) (b : κ → ℤ) (B : ℕ)
    (hA : ∀ k j, |A k j| ≤ 2 ^ B) (hb : ∀ k, |b k| ≤ 2 ^ B) {x : ι → ℝ} (hx : 0 ≤ x)
    (hAx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun k ↦ (b k : ℝ)) :
    ∃ q : ι → ℚ, 0 ≤ q ∧ (A.map (Int.cast : ℤ → ℚ)) *ᵥ q = (fun k ↦ (b k : ℚ)) ∧
      ∀ j, (q j).num.natAbs.size ≤ (Fintype.card ι + Fintype.card κ + B + 2) ^ 2 ∧
        (q j).den.size ≤ (Fintype.card ι + Fintype.card κ + B + 2) ^ 2 := by
  obtain ⟨q, hq0, hAq, hbound⟩ := exists_rat_nonneg_mulVec_eq_abs_le A b B hA hb hx hAx
  refine ⟨q, hq0, hAq, fun j ↦ ?_⟩
  set n := Fintype.card ι
  set m := Fintype.card κ
  have hK : n * (n + m + 2 * B) + 1 ≤ (n + m + B + 2) ^ 2 := by nlinarith
  have hsize : ∀ a : ℕ, a ≤ n.factorial * (m * 4 ^ B + 1) ^ n →
      a.size ≤ (n + m + B + 2) ^ 2 := by
    intro a ha
    refine le_trans (Nat.size_le.mpr ?_) hK
    calc a ≤ 2 ^ (n * (n + m + 2 * B)) := ha.trans (factorial_mul_pow_le_two_pow n m B)
      _ < 2 ^ (n * (n + m + 2 * B) + 1) := Nat.pow_lt_pow_succ (by norm_num)
  exact ⟨hsize _ (hbound j).1, hsize _ (hbound j).2⟩

end Witness

end MathlibExt.Analysis.Convex.LPBasic
