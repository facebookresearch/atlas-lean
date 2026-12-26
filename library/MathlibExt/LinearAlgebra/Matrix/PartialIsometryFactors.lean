/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.Factorizations.SVD
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NoncommRing

/-!
# Exact factor counts for partial isometries

A zero singular direction provides one spare coordinate. At each multiplication after the
first factor, each spare coordinate can realize one further singular value strictly between
zero and one. The defect rank gives the matching obstruction.
-/

namespace Matrix
namespace PartialFactor

open scoped Matrix.Norms.L2Operator ComplexOrder
open Module

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev M (n : Type*) := Matrix n n ℂ
private abbrev PI (A : M n) := A * Aᴴ * A = A
private abbrev Fac (k : ℕ) (A : M n) := ∃ l : List (M n), l.length = k ∧
  (∀ X ∈ l, PI X) ∧ l.prod = A
private abbrev defect (A : M n) := 1 - Aᴴ * A
private noncomputable abbrev null (A : M n) := finrank ℂ (LinearMap.ker A.mulVecLin)
private abbrev D (d : n → ℝ) := diagonal fun i ↦ (d i : ℂ)

omit [DecidableEq n] in
private lemma rank_null (A : M n) : A.rank + null A = Fintype.card n := by
  simpa only [Matrix.finrank_range_mulVecLin, finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

private lemma pi_norm {A : M n} (h : PI A) : ‖A‖ ≤ 1 := by
  have e : IsStarProjection (star A * A) := ⟨by
    change Aᴴ * A * (Aᴴ * A) = Aᴴ * A
    simpa only [Matrix.mul_assoc] using congrArg (Aᴴ * ·) h,
    by simp [IsSelfAdjoint, star_mul]⟩
  have b := e.norm_le
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith [sq_nonneg (‖A‖ - 1)]

private lemma defect_le_null {A : M n} (h : PI A) : (defect A).rank ≤ null A := by
  rw [← Matrix.finrank_range_mulVecLin]
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  change A *ᵥ ((1 - Aᴴ * A) *ᵥ v) = 0
  rw [mulVec_mulVec, mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self, zero_mulVec]

private lemma defect_mul (A B : M n) :
    (defect (A * B)).rank ≤ (defect A).rank + (defect B).rank := by
  have e : defect (A * B) = Bᴴ * defect A * B + defect B := by
    simp only [defect, conjTranspose_mul]; noncomm_ring
  rw [e]; apply (rank_add_le _ _).trans
  exact Nat.add_le_add_right ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) _

private lemma necessary (l : List (M n)) (good : ∀ X ∈ l, PI X) :
    (defect l.prod).rank ≤ l.length * null l.prod := by
  induction l with
  | nil => simp [defect]
  | cons a l ih =>
    have aa := rank_null a; have bb := rank_null l.prod; have cc := rank_null (a * l.prod)
    have r₁ := rank_mul_le_left a l.prod; have r₂ := rank_mul_le_right a l.prod
    have na : null a ≤ null (a * l.prod) := by omega
    have nb : null l.prod ≤ null (a * l.prod) := by omega
    have ha := defect_le_null (good a (by simp))
    have hb := ih (fun X hx ↦ good X (by simp [hx]))
    simp only [List.prod_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (l.length * _)]
    apply (defect_mul ..).trans
    exact Nat.add_le_add (ha.trans na) (hb.trans (Nat.mul_le_mul_left _ nb))

private lemma norm_prod (l : List (M n)) (hl : l ≠ []) (good : ∀ X ∈ l, PI X) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := pi_norm (good a (by simp))
    by_cases h : l = []
    · simpa [h] using ha
    · have hb := ih h (fun X hx ↦ good X (by simp [hx]))
      rw [List.prod_cons]
      exact (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
        (by simpa using hb))

private lemma unit_left (U : unitaryGroup n ℂ) {A : M n} (h : PI A) : PI (U.val * A) := by
  have uu : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  change _ * _ * _ = _; rw [conjTranspose_mul]
  calc _ = U.val * (A * Aᴴ * (U.valᴴ * U.val) * A) := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [uu, Matrix.mul_one, h]

private lemma unit_right (U : unitaryGroup n ℂ) {A : M n} (h : PI A) : PI (A * U.val) := by
  have uu : U.val * U.valᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  change _ * _ * _ = _; rw [conjTranspose_mul]
  calc _ = A * (U.val * U.valᴴ) * Aᴴ * A * U.val := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [uu, Matrix.mul_one, h]

private lemma fac_units {k : ℕ} {A : M n} (h : Fac k A) (hk : 0 < k) (U V : unitaryGroup n ℂ) :
    Fac k (U.val * A * V.val) := by
  obtain ⟨l, rfl, good, rfl⟩ := h
  cases l with
  | nil => simp at hk
  | cons a l =>
    induction l generalizing a with
    | nil =>
      refine ⟨[U.val * a * V.val], rfl, ?_, by simp⟩
      simpa using (unit_right V (unit_left U (good a (by simp))))
    | cons b l ih =>
      obtain ⟨tail, len, ok, prod⟩ := ih b (by simp) (fun X hx ↦ good X (by simp [hx]))
      -- The tail witness includes a left unitary; cancel it at the preceding factor.
      let head := U.val * a * (star U).val
      refine ⟨head :: tail, by simp [len], ?_, ?_⟩
      · intro X hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact unit_right (star U) (unit_left U (good a (by simp)))
        · exact ok X hx
      · simp only [List.prod_cons, prod, head, Matrix.mul_assoc]
        have uu : (star U).val * U.val = 1 := Unitary.coe_star_mul_self U
        rw [← Matrix.mul_assoc (star U).val U.val, uu, Matrix.one_mul]

-- The unused rows indexed by `z` accept one orthogonal column component per selected coordinate.
private lemma batch (z s : Finset n) (dis : Disjoint s z) (cap : s.card ≤ z.card)
    (d : n → ℝ) (lo : ∀ i, 0 ≤ d i) (hi : ∀ i, d i ≤ 1) :
    ∃ C : M n, PI C ∧ ∀ (w : n → ℝ), (∀ i ∈ z, w i = 0) →
      D w * C = D (fun i ↦ if i ∈ s then w i * d i else w i) := by
  classical
  let e : s ↪ z := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using cap))
  let a (i : n) : ℝ := if i ∈ z then 0 else if i ∈ s then d i else 1
  let b (i : n) : ℝ := Real.sqrt (1 - (d i) ^ 2)
  let R : M n := of fun i j ↦ if h : j ∈ s then
    (if i = (e ⟨j, h⟩).val then (b j : ℂ) else 0) else 0
  let C := D a + R
  have outside (i j) (hz : i ∉ z) : R i j = 0 := by
    dsimp [R]; split_ifs with h eq <;> try rfl
    exact (hz (eq ▸ (e ⟨j, h⟩).property)).elim
  have annihilate (w : n → ℝ) (hw : ∀ i ∈ z, w i = 0) : D w * R = 0 := by
    ext i j; rw [diagonal_mul]; by_cases hz : i ∈ z
    · simp [hw i hz]
    · simp [outside i j hz]
  have da : (D a)ᴴ = D a := by simp [D]
  have zeroR : D a * R = 0 := annihilate a (fun i h ↦ by simp [a, h])
  have zeroL : Rᴴ * D a = 0 := by
    simpa only [conjTranspose_mul, da, conjTranspose_zero] using congrArg conjTranspose zeroR
  have gram : Rᴴ * R = D (fun i ↦ if i ∈ s then (b i) ^ 2 else 0) := by
    ext i j; rw [Matrix.mul_apply]; by_cases hs : i ∈ s <;> by_cases ht : j ∈ s
    · by_cases he : i = j
      · subst j; simp [R, hs, D, conjTranspose_apply, sq]
      · have ne : (e ⟨i, hs⟩).val ≠ (e ⟨j, ht⟩).val := fun eq ↦
          he (congrArg Subtype.val (e.injective (Subtype.ext eq)))
        simp [R, hs, ht, D, conjTranspose_apply, he, Ne.symm ne]
    · simp [R, ht, D, conjTranspose_apply, diagonal_apply]; aesop
    · simp [R, hs, D, conjTranspose_apply, diagonal_apply]
    · simp [R, hs, ht, D, conjTranspose_apply, diagonal_apply]
  let p (i : n) : ℝ := if i ∈ z then 0 else 1
  have initial : Cᴴ * C = D p := by
    simp only [C, conjTranspose_add, add_mul, mul_add, da, zeroL, zeroR, zero_add, add_zero, gram,
      D, diagonal_mul_diagonal]
    rw [diagonal_add]; apply congrArg diagonal; funext i
    change (a i : ℂ) * (a i : ℂ) + ((if i ∈ s then (b i) ^ 2 else 0 : ℝ) : ℂ) = (p i : ℂ)
    by_cases hz : i ∈ z <;> by_cases hs : i ∈ s
    · exact (Finset.disjoint_left.mp dis hs hz).elim
    · simp [p, a, hz, hs]
    · have ebi := Real.sq_sqrt (show 0 ≤ 1 - (d i) ^ 2 by nlinarith [hi i, lo i])
      simp only [p, a, hz, hs, ite_true, ite_false, b]
      exact_mod_cast (show d i * d i + (Real.sqrt (1 - (d i) ^ 2)) ^ 2 = 1 by nlinarith [ebi])
    · simp [p, a, hz, hs]
  refine ⟨C, ?_, ?_⟩
  · change C * Cᴴ * C = C; rw [Matrix.mul_assoc, initial]; ext i j; rw [mul_diagonal]
    by_cases hz : j ∈ z
    · have ns : j ∉ s := fun h ↦ Finset.disjoint_left.mp dis h hz
      simp [C, R, a, p, hz, ns, D, diagonal_apply]; aesop
    · simp [p, hz]
  · intro w hw; rw [show C = D a + R from rfl, mul_add, annihilate w hw, add_zero,
      D, D, diagonal_mul_diagonal]; congr 1; funext i
    by_cases hz : i ∈ z <;> by_cases hs : i ∈ s <;> simp [a, *]

private lemma batches (z : Finset n) (d : n → ℝ) (lo : ∀ i, 0 ≤ d i) (hi : ∀ i, d i ≤ 1)
    (r : ℕ) (s : Finset n) (dis : Disjoint s z) (cap : s.card ≤ r * z.card) :
    Fac (r + 1) (D fun i ↦ if i ∈ z then 0 else if i ∈ s then d i else 1) := by
  classical
  induction r generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using cap))
    subst s
    let P := D (fun i ↦ if i ∈ z then 0 else 1)
    have good : PI P := by
      change P * Pᴴ * P = P; simp only [P, D, diagonal_conjTranspose, diagonal_mul_diagonal]
      apply congrArg diagonal; funext i; by_cases h : i ∈ z <;> simp [h]
    exact ⟨[P], rfl, by simpa using good, by simp [P]⟩
  | succ r ih =>
    obtain ⟨t, ts, tc⟩ := Finset.exists_subset_card_eq (min_le_left s.card z.card)
    have dis' : Disjoint t z := dis.mono_left ts
    have ds : Disjoint (s \ t) z := dis.mono_left Finset.sdiff_subset
    have cap' : (s \ t).card ≤ r * z.card := by
      rw [Finset.card_sdiff_of_subset ts, tc]; rw [Nat.succ_mul] at cap; omega
    obtain ⟨l, len, all, eq⟩ := ih (s \ t) ds cap'
    obtain ⟨C, hc, mul⟩ := batch z t dis' (tc.trans_le (min_le_right ..)) d lo hi
    let w (i : n) : ℝ := if i ∈ z then 0 else if i ∈ s \ t then d i else 1
    have hw : ∀ i ∈ z, w i = 0 := fun i hz ↦ by simp [w, hz]
    refine ⟨l ++ [C], by simp [len], ?_, ?_⟩
    · intro X hx; rcases List.mem_append.mp hx with h | h
      · exact all X h
      · simpa using (List.mem_singleton.mp h ▸ hc : PI X)
    · rw [List.prod_append, List.prod_singleton, eq, mul w hw]
      apply congrArg D; funext i
      by_cases ht : i ∈ t
      · have hs := ts ht
        have hz := Finset.disjoint_left.mp dis hs
        simp [w, ht, hs, hz]
      · by_cases hs : i ∈ s <;> by_cases hz : i ∈ z <;> simp [w, ht, hs, hz]

private lemma frame_rank (U V : unitaryGroup n ℂ) (X : M n) :
    (U.val * X * V.val).rank = X.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe)]

private lemma frame_defect_rank (U V : unitaryGroup n ℂ) (X : M n) :
    (defect (U.val * X * V.val)).rank = (defect X).rank := by
  have u : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  have v : V.valᴴ * V.val = 1 := Unitary.star_mul_self_of_mem V.property
  have eq : defect (U.val * X * V.val) = (star V).val * defect X * V.val := by
    change 1 - (U.val * X * V.val)ᴴ * (U.val * X * V.val) = V.valᴴ * (1 - Xᴴ * X) * V.val
    simp only [conjTranspose_mul, mul_sub, sub_mul, Matrix.mul_one, v, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, u, Matrix.one_mul]
  rw [eq, frame_rank]

private lemma diagonal_sufficient (d : n → ℝ) (lo : ∀ i, 0 ≤ d i) (hi : ∀ i, d i ≤ 1)
    (r : ℕ) (cap : (defect (D d)).rank ≤ (r + 1) * null (D d)) : Fac (r + 1) (D d) := by
  classical
  let z := Finset.univ.filter fun i ↦ d i = 0
  let s := Finset.univ.filter fun i ↦ d i ≠ 0 ∧ d i ≠ 1
  have nz : null (D d) = z.card := by
    have h := rank_null (D d)
    have hr : (D d).rank = (Finset.univ.filter fun i ↦ d i ≠ 0).card := by
      rw [D, rank_diagonal, Fintype.card_subtype]; simp
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
      (p := fun i ↦ d i = 0)
    simp only [Finset.card_univ] at hcard
    rw [hr] at h
    have hc : z.card + (Finset.univ.filter fun i ↦ d i ≠ 0).card = Fintype.card n := by
      simpa only [z] using! hcard
    omega
  have dis : Disjoint s z := Finset.disjoint_left.mpr fun i hs hz ↦
    ((Finset.mem_filter.mp hs).2.1) ((Finset.mem_filter.mp hz).2)
  have dr : (defect (D d)).rank = (z ∪ s).card := by
    have e : defect (D d) = diagonal fun i ↦ (1 : ℂ) - (d i : ℂ) * (d i : ℂ) := by
      change 1 - (D d)ᴴ * D d = _; rw [show (D d)ᴴ = D d by simp [D], D, diagonal_mul_diagonal]
      rw [← diagonal_one, diagonal_sub]
    rw [e, rank_diagonal, Fintype.card_subtype]; apply congrArg Finset.card; ext i
    simp only [z, s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have iff : (1 : ℂ) - (d i : ℂ) * (d i : ℂ) = 0 ↔ d i = 1 := by
      constructor
      · intro ht; have eq := sub_eq_zero.mp ht
        have he : (1 : ℝ) = d i * d i := by exact_mod_cast eq
        nlinarith [lo i, hi i, sq_nonneg (1 - d i)]
      · rintro h; simp [h]
    rw [ne_eq, iff]; by_cases h : d i = 0 <;> simp [h]
  rw [dr, Finset.card_union_of_disjoint dis.symm, nz, Nat.succ_mul] at cap
  obtain ⟨l, hl, hg, he⟩ := batches z d lo hi r s dis (by omega)
  refine ⟨l, hl, hg, he.trans ?_⟩
  apply congrArg D; funext i
  by_cases h : d i = 0 <;> by_cases t : d i = 1 <;> simp [z, s, h, t]

end PartialFactor

open scoped Matrix.Norms.L2Operator in
open PartialFactor in
/-- **Kuo–Wu factor count for partial isometries.** Let $A$ be a complex square matrix and let
$k$ be a positive integer. The matrix $A$ is a product of exactly $k$ square partial isometries
of its size if and only if its Euclidean operator norm is at most one and
$\operatorname{rank}(I-A^*A)\le k\dim_{\mathbb C}\ker A$. A factor $X$ is a partial isometry
when $XX^*X=X$. The factors are ordered; they need not commute or be projections.

Source: K.-H. Kuo and P. Y. Wu, *Factorization of Matrices into Partial Isometries*, Proc. Amer.
Math. Soc. 105 (1989), no. 2, 263–272, Theorem 2.2(1)–(2), p. 264
([authors’ institutional copy](https://hdl.handle.net/11536/4410)).
The proof of Lemma 2.1 on that page records the partial-isometry identity. -/
public theorem exists_partialIsometry_factors_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) (hk : 0 < k) :
    (∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ X ∈ l, X * Xᴴ * X = X) ∧ l.prod = A) ↔
    ‖A‖ ≤ 1 ∧ (1 - Aᴴ * A).rank ≤ k * Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
  constructor
  · rintro ⟨l, rfl, hg, rfl⟩; exact ⟨norm_prod l (by rintro rfl; simp at hk) hg, necessary l hg⟩
  · rintro ⟨hN, hD⟩
    obtain ⟨U, V, d, lo, he⟩ := exists_unitaryGroup_diagonal_nonneg A
    let W := star V
    have frame : A = U.val * D d * W.val := he
    have hn : ‖D d‖ ≤ 1 := by
      rwa [frame, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul] at hN
    have hi (i : n) : d i ≤ 1 := by
      rw [D, l2_opNorm_diagonal] at hn
      have h := (norm_le_pi_norm (fun i ↦ (d i : ℂ)) i).trans hn
      simpa [abs_of_nonneg (lo i)] using h
    have rk : A.rank = (D d).rank := frame ▸ frame_rank U W (D d)
    have nu : null A = null (D d) := by have a := rank_null A; have b := rank_null (D d); omega
    change (defect A).rank ≤ k * null A at hD
    rw [nu, frame, frame_defect_rank] at hD
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [frame]; exact fac_units (diagonal_sufficient d lo hi r hD) hk U W

end Matrix
