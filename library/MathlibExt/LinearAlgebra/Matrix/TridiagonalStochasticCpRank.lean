/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cp-rank of positive semidefinite irreducible tridiagonal doubly stochastic matrices

Pivoting at the first diagonal entry preserves the band and all the remaining positive edges.
Only the last pivot can be zero. Dropping that column, rather than dividing by its pivot,
gives a nonnegative lower bidiagonal Gram factor of full column rank even in the singular case.
-/

open Finset

namespace Matrix.TridiagonalCpRank

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private def band {n : ℕ} (A : Sq n) := ∀ i j : Fin n, i.val + 1 < j.val → A i j = 0
private def chain {n : ℕ} (A : Sq n) := ∀ i j : Fin n, j.val = i.val + 1 → 0 < A i j
private def lower {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) :=
  ∀ i j, i.val < j.val ∨ j.val + 1 < i.val → V i j = 0

-- A missing consecutive edge prevents every power of the matrix from crossing that cut.
private theorem chain_of_irred {n : ℕ} {A : Sq n} (hb : band A) (hi : A.IsIrreducible) :
    chain A := by
  intro i j hij
  by_contra! hp
  have hz : A i j = 0 := le_antisymm hp (hi.nonneg i j)
  have cut (u w : Fin n) (hu : u.val ≤ i.val) (hw : i.val < w.val) : A u w = 0 := by
    by_cases hadj : u.val + 1 < w.val
    · exact hb _ _ hadj
    · have he : u = i := Fin.ext (by omega)
      have he' : w = j := Fin.ext (by omega)
      simpa only [he, he'] using hz
  have closed (k : ℕ) (w : Fin n) (hw : i.val < w.val) : (A ^ k) i w = 0 := by
    induction k generalizing w with
    | zero => simp [show i ≠ w from fun h ↦ by subst w; omega]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.val ≤ i.val
      · rw [cut t w ht hw, mul_zero]
      · rw [ih t (by omega), zero_mul]
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hi.nonneg).mp hi i j
  rw [closed k j (by omega)] at hk
  exact lt_irrefl _ hk

private def u {n : ℕ} (A : Sq (n + 1)) (i : Fin n) := A 0 i.succ
-- Eliminate the first row and column at a positive pivot.
private noncomputable def residual {n : ℕ} (A : Sq (n + 1)) : Sq n := fun i j ↦
  A i.succ j.succ - u A i * u A j / A 0 0

private theorem residual_psd {n : ℕ} {A : Sq (n + 1)} (hp : A.PosSemidef) (ha : 0 < A 0 0) :
    (residual A).PosSemidef := by
  let T : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j ↦
    Fin.cases (-u A j / A 0 0) (fun t ↦ if t = j then 1 else 0) i
  have ht0 (j : Fin n) : T 0 j = -u A j / A 0 0 := rfl
  have hts (i j : Fin n) : T i.succ j = if i = j then 1 else 0 := rfl
  have htt (i : Fin n) (j : Fin (n + 1)) : Tᴴ i j = T j i := rfl
  have hsym := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  have hAT (i : Fin (n + 1)) (j : Fin n) :
      (A * T) i j = A i 0 * (-u A j / A 0 0) + A i j.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [ht0, hts, mul_ite]
  have hz (j : Fin n) : (A * T) 0 j = 0 := by rw [hAT]; unfold u; field_simp; ring
  have h : Tᴴ * (A * T) = residual A := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hz, mul_zero, zero_add]
    simp only [htt, hts, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hAT, residual, hsym.apply 0 i.succ]
    unfold u
    ring
  rw [← h, ← Matrix.mul_assoc]
  exact hp.conjTranspose_mul_mul_same T

private theorem residual_off {n : ℕ} {A : Sq (n + 1)} (hb : band A) {i j : Fin n} (h : i < j) :
    residual A i j = A i.succ j.succ := by
  have h₀ : u A j = 0 := hb 0 j.succ (by simp only [Fin.val_zero, Fin.val_succ]; omega)
  simp [residual, h₀]

-- A positive edge forces a positive first pivot by its two-by-two principal minor.
private theorem pivot_pos {n : ℕ} {A : Sq (n + 2)} (hp : A.PosSemidef) (hc : chain A) :
    0 < A 0 0 := by
  have hb := hc 0 (0 : Fin (n + 1)).succ (by simp)
  let f : Fin 2 → Fin (n + 2) := ![0, (0 : Fin (n + 1)).succ]
  have h : 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa [Matrix.det_fin_two, f, Matrix.submatrix] using (hp.submatrix f).det_nonneg
  by_contra! hz
  have e : A 0 0 = 0 := le_antisymm hz hp.diag_nonneg
  have hs' := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).apply 0 (1 : Fin (n + 2))
  have hb' : 0 < A 0 1 := by simpa using hb
  rw [e, zero_mul, hs'] at h
  linarith only [h, mul_pos hb' hb']

-- Prepend the normalized pivot column, and extend the old columns by a zero top entry.
private def grow {n r : ℕ} (p : ℝ) (z : Fin n → ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin (n + 1)) (Fin (r + 1)) ℝ := fun i j ↦
  Fin.cases (Fin.cases p (fun _ ↦ 0) j) (fun i ↦ Fin.cases (z i) (V i) j) i

private def cert {n : ℕ} (A : Sq n) := ∃ r : ℕ, r ≤ n ∧ n ≤ r + 1 ∧
  ∃ V : Matrix (Fin n) (Fin r) ℝ, (∀ i j, 0 ≤ V i j) ∧ lower V ∧
    V * Vᵀ = A ∧ ∀ x : Fin r → ℝ, V *ᵥ x = 0 → x = 0

private theorem zero_cert {n : ℕ} (hn : n ≤ 1) : cert (0 : Sq n) := by
  refine ⟨0, Nat.zero_le _, hn, 0, ?_, ?_, ?_, ?_⟩
  · simp
  · intro i j; exact Fin.elim0 j
  · simp
  · intro x _; exact Subsingleton.elim _ _

private theorem grow_cert {n : ℕ} {A : Sq (n + 1)} (hp : A.PosSemidef) (hb : band A)
    (hc : chain A) (ha : 0 < A 0 0) (hd : cert (residual A)) : cert A := by
  obtain ⟨r, hr, hs, V, hv, hl, hg, hi⟩ := hd
  let p := Real.sqrt (A 0 0)
  let z := fun i ↦ u A i / p
  have hpos : 0 < p := Real.sqrt_pos.2 ha
  have hsq : p * p = A 0 0 := Real.mul_self_sqrt ha.le
  have hz (i : Fin n) : 0 ≤ z i := by
    apply div_nonneg _ hpos.le
    by_cases h : i.val = 0
    · exact (hc 0 i.succ (by simp [h])).le
    · rw [u, hb _ _ (by simp only [Fin.val_zero, Fin.val_succ]; omega)]
  have hzp (i : Fin n) : z i * p = u A i := div_mul_cancel₀ _ hpos.ne'
  have hzz (i j : Fin n) : z i * z j = u A i * u A j / A 0 0 := by
    rw [← hsq]; exact div_mul_div_comm ..
  refine ⟨r + 1, by omega, by omega, grow p z V, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [grow, hpos.le, hz, hv]
  · intro i j h
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp_all [grow]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hval : 0 < i.val := by simp only [Fin.val_zero, Fin.val_succ] at h; omega
        have e := hb 0 i.succ (by simp only [Fin.val_zero, Fin.val_succ]; omega)
        simp [grow, z, u, e]
      | succ j => exact hl i j (by simpa only [Fin.val_succ, Nat.add_lt_add_iff_right] using h)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [grow] using hsq
      | succ j => simpa [grow, mul_comm p, u] using hzp j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have he := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).apply 0 i.succ
        simpa [grow, u, he] using hzp i
      | succ j =>
        change z i * z j + (V * Vᵀ) i j = _
        rw [hzz, hg, residual]
        ring
  · intro x he
    have hx0 := congrFun he 0
    change (∑ j, grow p z V 0 j * x j) = 0 at hx0
    rw [Fin.sum_univ_succ] at hx0
    have hx : x 0 = 0 := by simpa [grow, hpos.ne'] using hx0
    have htail : V *ᵥ (fun j ↦ x j.succ) = 0 := by
      ext i
      have e := congrFun he i.succ
      change (∑ j, grow p z V i.succ j * x j) = 0 at e
      simpa [Fin.sum_univ_succ, grow, hx, Matrix.mulVec, dotProduct] using e
    exact funext <| Fin.cases hx (fun j ↦ congrFun (hi _ htail) j)

private theorem construct {n : ℕ} (A : Sq n) (hp : A.PosSemidef) (hb : band A) (hc : chain A) :
    cert A := by
  induction n with
  | zero =>
    have e : A = 0 := Subsingleton.elim _ _
    rw [e]; exact zero_cert (by omega)
  | succ n ih =>
    by_cases ha : 0 < A 0 0
    · apply grow_cert hp hb hc ha
      refine ih (residual A) (residual_psd hp ha) ?_ ?_
      · intro i j h
        rw [residual_off hb (show i < j from by omega)]
        exact hb _ _ (by simp only [Fin.val_succ]; omega)
      · intro i j h
        rw [residual_off hb (show i < j from by omega)]
        exact hc _ _ (by simp only [Fin.val_succ]; omega)
    · cases n with
      | zero =>
        have e : A = 0 := by
          ext i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          simpa [hi, hj] using le_antisymm (le_of_not_gt ha) hp.diag_nonneg
        rw [e]; exact zero_cert le_rfl
      | succ n => exact (ha (pivot_pos hp hc)).elim

private theorem rank_cert {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hi : ∀ x : Fin r → ℝ, V *ᵥ x = 0 → x = 0) : (V * Vᵀ).rank = r := by
  have hker : LinearMap.ker V.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr hi
  have hr := V.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hr
  rw [rank_self_mul_transpose]
  exact hr

/-- **A rank-sized nonnegative bidiagonal factor for a semidefinite tridiagonal matrix.**

Let $A$ be real positive semidefinite, with zero entries above the first superdiagonal and
strictly positive entries on that superdiagonal. Then $A=BB^T$ for an entrywise nonnegative
lower bidiagonal matrix with exactly $\operatorname{rank}(A)$ columns. The rank deficiency
is at most one. No assumption on row or column sums is needed.

Source: L. Cao, D. McLaren and S. Plosker, *The complete positivity of symmetric tridiagonal
and pentadiagonal matrices*, Special Matrices 11 (2023), no. 1, article 20220173,
[DOI](https://doi.org/10.1515/spma-2022-0173), read in
[arXiv:2009.05100v3](https://arxiv.org/pdf/2009.05100v3#page=4), (2), p. 4, Proposition 3,
pp. 6–7, and Corollary 3, p. 11. Proposition 3 treats positive definite matrices; Corollary 3
states the rank equality in the doubly stochastic setting. The semidefinite factorization
without stochasticity, including the singular case, is proved here. -/
public theorem exists_bidiagonal_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosSemidef)
    (hb : ∀ i j : Fin n, i.val + 1 < j.val → A i j = 0)
    (hc : ∀ i j : Fin n, j.val = i.val + 1 → 0 < A i j) :
    n ≤ A.rank + 1 ∧ ∃ B : Matrix (Fin n) (Fin A.rank) ℝ,
      (∀ i j, 0 ≤ B i j) ∧ (∀ i j, i.val < j.val ∨ j.val + 1 < i.val → B i j = 0) ∧
      B * Bᵀ = A := by
  obtain ⟨r, _, hn, V, hv, hl, hg, hi⟩ := construct A hp hb hc
  have hr := rank_cert hi
  rw [hg] at hr
  subst r
  exact ⟨hn, V, hv, hl, hg⟩

/-- **The cp-rank of an irreducible semidefinite tridiagonal doubly stochastic matrix.**

For a nonempty real positive semidefinite irreducible tridiagonal doubly stochastic matrix $A$,
the least $r$ admitting an entrywise nonnegative factor $A=BB^T$ with $r$ columns is its
ordinary rank. That rank is positive; it equals the order if $A$ has full rank and is one less
otherwise. In particular the cp-rank conclusion also applies to singular matrices.

Source: L. Cao, D. McLaren and S. Plosker, *The complete positivity of symmetric tridiagonal
and pentadiagonal matrices*, Special Matrices 11 (2023), no. 1, article 20220173,
[DOI](https://doi.org/10.1515/spma-2022-0173), read in
[arXiv:2009.05100v3](https://arxiv.org/pdf/2009.05100v3#page=11), Definition 1, p. 3,
irreducibility on p. 9, and Corollary 3, p. 11, which states this equality. Its proof treats
the $2\times2$ all-$\tfrac12$ matrix as the only singular case; already at $n=3$ the matrix with
both consecutive off-diagonals $1/3$ and diagonal $(2,1,2)/3$ is singular. The singular case is
proved here. -/
public theorem cp_rank_eq_rank {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hp : A.PosSemidef) (hi : A.IsIrreducible) (hs : A ∈ doublyStochastic ℝ (Fin (n + 1)))
    (hb : ∀ i j : Fin (n + 1), i.val + 1 < j.val → A i j = 0) :
    0 < A.rank ∧ (A.rank = n ∨ A.rank = n + 1) ∧
      IsLeast {r : ℕ | ∃ B : Matrix (Fin (n + 1)) (Fin r) ℝ,
        (∀ i j, 0 ≤ B i j) ∧ B * Bᵀ = A} A.rank := by
  obtain ⟨hn, B, hB, _, hgram⟩ := exists_bidiagonal_gram A hp hb (chain_of_irred hb hi)
  have hpos : 0 < A.rank := by
    by_contra! h
    have hzero : LinearMap.range A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hmem : (1 : Fin (n + 1) → ℝ) ∈ LinearMap.range A.mulVecLin :=
      ⟨1, mulVec_one_of_mem_doublyStochastic hs⟩
    rw [hzero, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0 : (1 : ℝ) = 0)
  have hub := A.rank_le_width
  refine ⟨hpos, by omega, ⟨B, hB, hgram⟩, ?_⟩
  rintro r ⟨V, _, hV⟩
  rw [← hV]
  exact (V.rank_mul_le_left Vᵀ).trans V.rank_le_width

end Matrix.TridiagonalCpRank
