/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-!
# Symmetric matrices over finite fields by rank

Border a symmetric matrix by an arbitrary vector and scalar. When the vector belongs to the
image, exactly one scalar preserves rank and the others raise it by one. Outside the image,
the new row and column each raise the rank. The resulting recurrence and the Gaussian flag
identity determine the rank counts without classifying bilinear forms by type.
-/

namespace Matrix.SymCount

private def border {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : K) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
    (Matrix.of fun _ _ : Unit => a)

open scoped Classical in
/-- A symmetric border in the image adds one rank exactly when its scalar residual is nonzero. -/
private theorem rank_border_in {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsSymm) (y : Fin n → K) (a : K) :
    (border A (A *ᵥ y) a).rank = A.rank + (if a = (A *ᵥ y) ⬝ᵥ y then 0 else 1) := by
  let v := A *ᵥ y
  let D := Matrix.of fun _ _ : Unit => a - v ⬝ᵥ y
  let L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K := fromBlocks 1 0 (replicateRow Unit y) 1
  let U : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K := fromBlocks 1 (replicateCol Unit y) 0 1
  have hrow : replicateRow Unit y * A = replicateRow Unit v := by
    dsimp only [v]
    rw [← replicateRow_vecMul, ← vecMul_transpose A y, hA.eq]
  have hfac : L * fromBlocks A 0 0 D * U = border A v a := by
    simp only [L, U, border, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hrow, ← replicateCol_mulVec]
    congr 1
    ext i j
    change v ⬝ᵥ y + (a - v ⬝ᵥ y) = a
    exact add_sub_cancel _ _
  have hL : IsUnit L.det := by simp [L]
  have hU : IsUnit U.det := by simp [U]
  change (border A v a).rank = A.rank + (if a = v ⬝ᵥ y then 0 else 1)
  rw [← hfac, rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero₁₂_zero₂₁]
  by_cases h : a = v ⬝ᵥ y
  · have hD : D = 0 := by ext; simp [D, h]
    simp [h, hD]
  · have hD : IsUnit D.det := by simpa [D, det_unique, isUnit_iff_ne_zero] using sub_ne_zero.mpr h
    simp [h, rank_of_isUnit D ((isUnit_iff_isUnit_det D).mpr hD)]

/-- Removing a column outside the span of the other columns lowers rank by one. -/
private theorem rank_last_col_out {K m n : Type*} [Field K] [Finite m] [Fintype n]
    (M : Matrix m (n ⊕ Unit) K)
    (h : M.col (.inr ()) ∉ LinearMap.range (M.submatrix id Sum.inl).mulVecLin) :
    M.rank = (M.submatrix id Sum.inl).rank + 1 := by
  let _ : Fintype m := Fintype.ofFinite _
  have hcols : Set.range M.col = Set.range (M.submatrix id Sum.inl).col ∪ {M.col (.inr ())} := by
    ext x
    constructor
    · rintro ⟨j | ⟨⟩, rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨j, rfl⟩ | hlast)
      · exact ⟨.inl j, rfl⟩
      · exact ⟨.inr (), hlast.symm⟩
  rw [range_mulVecLin] at h
  rw [M.rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, hcols, Submodule.span_union]
  exact Submodule.finrank_sup_span_singleton h

private theorem rank_border_out {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsSymm) (v : Fin n → K) (hv : v ∉ LinearMap.range A.mulVecLin) (a : K) :
    (border A v a).rank = A.rank + 2 := by
  let B := border A v a
  let C := B.submatrix id Sum.inl
  -- Add the bottom row first. After transposing, its independence is exactly `hv`.
  have hrow : C.transpose.col (.inr ()) ∉ LinearMap.range
      (C.transpose.submatrix id Sum.inl).mulVecLin := by
    change v ∉ LinearMap.range A.transpose.mulVecLin
    rwa [hA.eq]
  have hC := rank_last_col_out C.transpose hrow
  rw [rank_transpose] at hC
  change C.rank = A.transpose.rank + 1 at hC
  rw [rank_transpose] at hC
  -- A column relation for the last column would restrict on the top rows to `A *ᵥ x = v`.
  have hcol : B.col (.inr ()) ∉ LinearMap.range C.mulVecLin := by
    rintro ⟨x, hx⟩
    apply hv
    exact ⟨x, funext fun i => congrFun hx (.inl i)⟩
  calc
    B.rank = C.rank + 1 := rank_last_col_out B hcol
    _ = A.rank + 2 := by rw [hC]

/-- Sum a two-valued function by counting its two pieces. -/
private theorem sum_two_values {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    (a b : ℕ) :
    (∑ x, if p x then a else b) =
      Fintype.card {x // p x} * a + (Fintype.card X - Fintype.card {x // p x}) * b := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, Fintype.card_subtype_compl]

open scoped Classical in
private theorem border_count {K : Type*} [Field K] [Finite K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm) (t : ℕ) :
    let q := Nat.card K
    let r := A.rank
    Nat.card {z : (Fin n → K) × K // (border A z.1 z.2).rank = t} =
      (if r = t then q ^ r else 0) + (if r + 1 = t then q ^ r * (q - 1) else 0) +
        (if r + 2 = t then (q ^ n - q ^ r) * q else 0) := by
  classical
  let := Fintype.ofFinite K
  dsimp only
  let q := Fintype.card K
  let r := A.rank
  let inside := (if r = t then 1 else 0) + (if r + 1 = t then q - 1 else 0)
  let outside := if r + 2 = t then q else 0
  have hfiber (v : Fin n → K) :
      (∑ a : K, if (border A v a).rank = t then 1 else 0) =
        if v ∈ LinearMap.range A.mulVecLin then inside else outside := by
    by_cases hv : v ∈ LinearMap.range A.mulVecLin
    · simp only [hv, ↓reduceIte]
      obtain ⟨y, hy⟩ := hv
      change A *ᵥ y = v at hy
      subst v
      let c := (A *ᵥ y) ⬝ᵥ y
      calc
        _ = ∑ a : K, if a = c then (if r = t then 1 else 0)
              else (if r + 1 = t then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [rank_border_in A hA]
          by_cases ha : a = c <;> simp [c, r] at ha ⊢ <;> simp [ha]
        _ = inside := by
          rw [sum_two_values, Fintype.card_subtype_eq]
          simp [inside, q, mul_ite]
    · by_cases ht : A.rank + 2 = t <;>
        simp [hv, rank_border_out A hA v hv, outside, q, r, ht]
  have him : Nat.card (LinearMap.range A.mulVecLin) = q ^ r := by
    simpa only [q, r, Matrix.rank, Nat.card_eq_fintype_card (α := K)] using
      (Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.range A.mulVecLin))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  simp_rw [hfiber]
  rw [sum_two_values]
  simp only [← Nat.card_eq_fintype_card, him, Nat.card_fun, Nat.card_fin]
  simp [inside, outside, q, r, Nat.card_eq_fintype_card, Nat.mul_add, mul_ite]

private noncomputable abbrev count (K : Type*) [Field K] (n t : ℕ) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K // A.IsSymm ∧ A.rank = t}

private abbrev Leading (K : Type*) (n : ℕ) := {A : Matrix (Fin n) (Fin n) K // A.IsSymm}

private theorem rebuild {K : Type*} {n : ℕ}
    {B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K} (hB : B.IsSymm) :
    border (B.submatrix Sum.inl Sum.inl) (fun i => B (.inl i) (.inr ())) (B (.inr ()) (.inr ())) =
      B := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · rfl
  · rfl
  · exact hB.apply (.inr ()) (.inl j)
  · rfl

/-- Read the leading block, last column and corner; symmetry supplies the last row. -/
private def borderEquiv (K : Type*) [Field K] (n t : ℕ) :
    {B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K // B.IsSymm ∧ B.rank = t} ≃
      (Σ A : Leading K n, {z : (Fin n → K) × K // (border A.1 z.1 z.2).rank = t}) where
  toFun B := ⟨⟨B.1.submatrix Sum.inl Sum.inl, B.2.1.submatrix Sum.inl⟩,
    ⟨(fun i => B.1 (.inl i) (.inr ()), B.1 (.inr ()) (.inr ())), by
      rw [rebuild B.2.1, B.2.2]⟩⟩
  invFun x := ⟨border x.1.1 x.2.1.1 x.2.1.2, x.1.2.fromBlocks rfl rfl, x.2.2⟩
  left_inv B := Subtype.ext (rebuild B.2.1)
  right_inv x := by rcases x with ⟨⟨A, hA⟩, ⟨⟨v, a⟩, hz⟩⟩; rfl

private def leadingEquiv (K : Type*) [Field K] (n t : ℕ) :
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) K // B.IsSymm ∧ B.rank = t} ≃
      (Σ A : Leading K n, {z : (Fin n → K) × K // (border A.1 z.1 z.2).rank = t}) := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
    finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finOneEquiv)
  refine (Equiv.subtypeEquiv (Matrix.reindex e e) ?_).trans (borderEquiv K n t)
  intro B
  rw [Matrix.isSymm_reindex_iff, Matrix.rank_reindex]

/-- A jump of `d` can contribute only from rank `t - d`, and only when `d ≤ t`. -/
private theorem sum_rank_jump (K : Type*) [Field K] (n t d : ℕ) [Fintype (Leading K n)]
    (w : ℕ → ℕ) :
    (∑ A : Leading K n, if A.1.rank + d = t then w A.1.rank else 0) =
      if d ≤ t then w (t - d) * count K n (t - d) else 0 := by
  classical
  by_cases hd : d ≤ t
  · simp only [hd, ite_true]
    have hc : (Finset.univ.filter (fun A : Leading K n => A.1.rank = t - d)).card =
        count K n (t - d) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun A : Matrix (Fin n) (Fin n) K => A.IsSymm) (fun A => A.rank = t - d))
    calc
      _ = ∑ A : Leading K n, if A.1.rank = t - d then w (t - d) else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : A.1.rank + d = t
        · have hr : A.1.rank = t - d := by omega
          rw [ite_eq_left h, ite_eq_left hr, hr]
        · have hr : A.1.rank ≠ t - d := by omega
          rw [ite_eq_right h, ite_eq_right hr]
      _ = _ := by rw [← Finset.sum_filter]; simp [hc, Nat.mul_comm]
  · simp only [hd, ite_false]
    apply Finset.sum_eq_zero
    intro A _
    exact ite_eq_right (show A.1.rank + d ≠ t by omega)

/-- Sum the fixed-leading-block count over all symmetric leading blocks. -/
private theorem rank_recurrence (K : Type*) [Field K] [Finite K] (n t : ℕ) :
    let q := Nat.card K
    count K (n + 1) t = q ^ t * count K n t +
      (if 1 ≤ t then q ^ (t - 1) * (q - 1) * count K n (t - 1) else 0) +
      (if 2 ≤ t then (q ^ n - q ^ (t - 2)) * q * count K n (t - 2) else 0) := by
  classical
  dsimp only
  let q := Nat.card K
  let _ := Fintype.ofFinite K
  rw [count, Nat.card_congr (leadingEquiv K n t), Nat.card_sigma]
  simp_rw [border_count _ (Subtype.property _) t]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simpa only [Nat.add_zero, Nat.zero_le, ite_true, Nat.sub_zero] using
        sum_rank_jump K n t 0 (fun r => q ^ r)
    · exact sum_rank_jump K n t 1 (fun r => q ^ r * (q - 1))
  · exact sum_rank_jump K n t 2 (fun r => (q ^ n - q ^ r) * q)

/-- The numerical flag identity for adjacent Gaussian binomial coefficients. -/
private theorem gaussBinom_flag (q n k : ℕ) :
    (q ^ n - q ^ k) * MathlibExt.gaussBinom q n k =
      q ^ k * (q ^ (k + 1) - 1) * MathlibExt.gaussBinom q n (k + 1) := by
  have balance (m j : ℕ) :
      q ^ m * MathlibExt.gaussBinom q m j + q ^ j * MathlibExt.gaussBinom q m (j + 1) =
        q ^ j * MathlibExt.gaussBinom q m j +
          q ^ j * q ^ (j + 1) * MathlibExt.gaussBinom q m (j + 1) := by
    induction m generalizing j with
    | zero => cases j <;> simp
    | succ m ih =>
      cases j with
      | zero =>
        have h := ih 0
        simp only [MathlibExt.gaussBinom_succ_succ, MathlibExt.gaussBinom_zero_right,
          pow_zero, pow_succ, one_mul, mul_one] at h ⊢
        linear_combination q * h
      | succ j =>
        have h := ih j
        have h' := ih (j + 1)
        simp only [MathlibExt.gaussBinom_succ_succ, pow_succ] at h h' ⊢
        linear_combination q * h + (q ^ j * q * q) * h'
  have h := balance n k
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.sub_mul]
  omega

open MathlibExt

private def full (q r : ℕ) := q ^ (r / 2 * (r / 2 + 1)) *
  ∏ i ∈ Finset.range ((r + 1) / 2), (q ^ (2 * i + 1) - 1)

private theorem odd_step (q m : ℕ) :
    full q (2 * m + 1) = (q ^ (2 * m + 1) - 1) * full q (2 * m) := by
  simp only [full, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.prod_range_succ]
  ac_rfl

private theorem even_step (q m : ℕ) :
    full q (2 * m + 2) = q ^ (2 * m + 2) * full q (2 * m + 1) := by
  simp only [full, show (2 * m + 2) / 2 = m + 1 by omega,
    show (2 * m + 2 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
  rw [show (m + 1) * (m + 1 + 1) = (2 * m + 2) + m * (m + 1) by ring, pow_add]
  ac_rfl

private theorem full_rec (q k : ℕ) (hq : 1 ≤ q) :
    full q (k + 2) = q ^ (k + 1) * (q - 1) * full q (k + 1) +
      q ^ (k + 1) * (q ^ (k + 1) - 1) * full q k := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain rfl : k = 2 * m := by omega
    rw [even_step, odd_step, pow_succ q (2 * m + 1)]
    have hp : 1 ≤ q ^ (2 * m + 1) := Nat.one_le_pow _ _ hq
    zify [hq, hp]; ring
  · obtain rfl : k = 2 * m + 1 := by omega
    have ha : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have hb : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [ha, odd_step, hb, even_step]
    rw [pow_succ q (2 * m + 2)]
    have hp := Nat.one_le_pow (2 * m + 2) q hq
    have hpp := Nat.mul_pos hp hq
    zify [hq, hp, hpp]; ring

private theorem count_formula (K : Type*) [Field K] [Finite K] (n t : ℕ) :
    count K n t = gaussBinom (Nat.card K) n t * full (Nat.card K) t := by
  let q := Nat.card K
  have hq : 1 ≤ q := Nat.card_pos (α := K)
  induction n generalizing t with
  | zero =>
    cases t with
    | zero =>
      have : Nonempty {A : Matrix (Fin 0) (Fin 0) K // A.IsSymm ∧ A.rank = 0} :=
        ⟨⟨0, isSymm_zero, rank_zero⟩⟩
      simp [count, Nat.card_unique, full]
    | succ t =>
      have : IsEmpty {A : Matrix (Fin 0) (Fin 0) K // A.IsSymm ∧ A.rank = t + 1} := by
        refine ⟨fun A => ?_⟩
        have h := A.2.2
        rw [show A.val = 0 from Subsingleton.elim .., rank_zero] at h
        omega
      simp [count, Nat.card_of_isEmpty]
  | succ n ih =>
    have step :=  rank_recurrence K n t
    simp_rw [ih] at step
    rw [step]
    cases t with
    | zero => simp
    | succ t =>
      cases t with
      | zero =>
        rw [gaussBinom_succ_succ]; simp [full]; ring
      | succ k =>
        simp only [show 1 ≤ k + 1 + 1 by omega,
          show 2 ≤ k + 1 + 1 by omega, ite_true, Nat.add_sub_cancel,
          show k + 1 + 1 - 2 = k by omega]
        change q ^ (k + 2) * (gaussBinom q n (k + 2) * full q (k + 2)) +
          q ^ (k + 1) * (q - 1) * (gaussBinom q n (k + 1) * full q (k + 1)) +
          (q ^ n - q ^ k) * q * (gaussBinom q n k * full q k) =
            gaussBinom q (n + 1) (k + 2) * full q (k + 2)
        have h := gaussBinom_flag q n k
        have he : (q ^ n - q ^ k) * q * (gaussBinom q n k * full q k) =
            gaussBinom q n (k + 1) * (q ^ (k + 1) * (q ^ (k + 1) - 1) * full q k) := by
          calc
            _ = ((q ^ n - q ^ k) * gaussBinom q n k) * q * full q k := by ac_rfl
            _ = _ := by rw [h, pow_succ q k]; ring
        rw [he, gaussBinom_succ_succ q n (k + 1)]
        rw [full_rec q k hq]
        ring

end Matrix.SymCount

namespace Matrix

/-- **Rank distribution of symmetric matrices over a finite field.** Over a field of order $q$,
let $m=\lfloor r/2\rfloor$. The number of symmetric $n\times n$ matrices of rank $r$ is

$$\binom{n}{r}_{q}\,q^{m(m+1)}\prod_{j=1}^{\lceil r/2\rceil}(q^{2j-1}-1).$$

The diagonal is unrestricted, including in characteristic two. Rank zero contributes one matrix;
for $r>n$ the count is zero.

Source: K.-U. Schmidt, *Quadratic and symmetric bilinear forms over finite fields and their
association schemes*, Algebraic Combinatorics 3 (2020), no. 1, 161–189,
[DOI](https://doi.org/10.5802/alco.88), read in
[arXiv:1803.04274v1](https://arxiv.org/pdf/1803.04274v1),
§2, pp. 5–7, Propositions 2.3–2.4. Schmidt identifies matrix and form rank and gives the
odd-rank count and the two even-rank type counts. For odd $q$, Schmidt identifies the
symmetric-form counts with the quadratic-form counts, credited to McEliece [17] following
Dickson [9]. For even $q$, Schmidt credits the symmetric-form counts to MacWilliams [16].
The sum over types in Gaussian-binomial form, including empty dimension and impossible ranks,
is derived here. -/
public theorem natCard_symmetric_rank (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    let q := Nat.card K
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.IsSymm ∧ A.rank = r} =
      MathlibExt.gaussBinom q n r * (q ^ (r / 2 * (r / 2 + 1)) *
        ∏ i ∈ Finset.range ((r + 1) / 2), (q ^ (2 * i + 1) - 1)) :=
  SymCount.count_formula K n r

end Matrix
