/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.InnerProductSpace.GramEquivalence
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive Vandermonde decomposition of singular Toeplitz matrices

A shift between two equal Gram matrices is unitary on the ambient space. Diagonalizing it
produces the frequencies. A Vandermonde minor counts the surviving nodes, and the Laurent
moments on the union of two proposed supports identify their weights.
-/

public section

open scoped BigOperators MatrixOrder ComplexOrder ComplexConjugate
open Finset WithLp

namespace Matrix
namespace ToeplitzVandermonde

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

private theorem rawAtoms (T : Mat n) (hT : T.PosSemidef)
    (hr : MetaMathlibExt.IsToeplitzMatrix (T.map Complex.re))
    (hi : MetaMathlibExt.IsToeplitzMatrix (T.map Complex.im)) :
    ∃ (z : Fin (n + 1) → ℂ) (p : Fin (n + 1) → ℝ), (∀ k, ‖z k‖ = 1) ∧ (∀ k, 0 ≤ p k) ∧
      ∀ i j, T i j = ∑ k, (p k : ℂ) * z k ^ i.val * star (z k ^ j.val) := by
  classical
  have adj (i j : Fin n) : T i.succ j.succ = T i.castSucc j.castSucc := by
    obtain ⟨a, ha⟩ := hr; obtain ⟨b, hb⟩ := hi
    have eq : (i.succ.val : ℤ) - j.succ.val = i.castSucc.val - (j.castSucc.val : ℤ) := by simp
    apply Complex.ext
    · change T.map Complex.re _ _ = T.map Complex.re _ _; rw [ha, ha, eq]
    · change T.map Complex.im _ _ = T.map Complex.im _ _; rw [hb, hb, eq]
  let F := CFC.sqrt T
  have ff : F * Fᴴ = T := by
    have h := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian.eq
    change Fᴴ = F at h; rw [h, ← sq]; exact CFC.sq_sqrt T hT.nonneg
  let v (i : Fin (n + 1)) := toLp 2 (F i)
  have gram (i j : Fin (n + 1)) : inner ℂ (v j) (v i) = T i j := by
    rw [← ff]; exact inner_matrix_row_row F F j i
  obtain ⟨U, hU⟩ := LinearIsometryEquiv.exists_apply_eq_of_inner_eq (v ∘ Fin.castSucc)
    (v ∘ Fin.succ) (fun i j ↦ (gram _ _).trans ((adj j i).symm.trans (gram _ _).symm))
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let A := U.toMatrix b.toBasis b.toBasis
  have hA : A ∈ unitaryGroup _ ℂ := U.toMatrix_mem_unitaryGroup b b
  obtain ⟨P, hP, z, hz⟩ := exists_unitary_diagonal_of_isStarNormal (isStarNormal_of_mem_unitary hA)
  have pp := mem_unitaryGroup_iff.mp hP
  have dz : diagonal z ∈ unitaryGroup _ ℂ := hz ▸ mul_mem (mul_mem (Unitary.star_mem hP) hA) hP
  have normz (k) : ‖z k‖ = 1 := by
    have eq := congrArg (fun M : Mat n ↦ M k k) (mem_unitaryGroup_iff.mp dz)
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, Pi.star_apply, one_apply_eq] at eq
    have e := congrArg norm eq
    simp only [norm_mul, norm_star, norm_one] at e
    nlinarith [norm_nonneg (z k)]
  let V : Mat n := of fun k j ↦ F j k
  have advance (i : Fin n) : A *ᵥ V.col i.castSucc = V.col i.succ := by
    have e := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis U.toLinearEquiv.toLinearMap
      (v i.castSucc)
    change A *ᵥ V.col i.castSucc = ofLp (U (v i.castSucc)) at e
    exact e.trans (congrArg ofLp (hU i))
  let W := star P * V
  have wstep (i : Fin n) : diagonal z *ᵥ W.col i.castSucc = W.col i.succ := calc
    _ = (diagonal z * star P) *ᵥ V.col i.castSucc := by rw [col_mul_eq_mulVec_col, mulVec_mulVec]
    _ = (star P * A) *ᵥ V.col i.castSucc := by rw [← hz, mul_assoc _ P, pp, mul_one]
    _ = W.col i.succ := by rw [← mulVec_mulVec, advance, col_mul_eq_mulVec_col]
  have powers (i : Fin (n + 1)) (k) : W k i = z k ^ i.val * W k 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := congrFun (wstep i) k
      rw [mulVec_diagonal] at h
      change z k * W k i.castSucc = W k i.succ at h
      rw [← h, ih]; simp [pow_succ, mul_comm, mul_assoc]
  have same : Wᴴ * W = Vᴴ * V := by
    simp only [W, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    change (Vᴴ * P) * (star P * V) = _; rw [mul_assoc, ← mul_assoc P, pp, one_mul]
  refine ⟨z, fun k ↦ Complex.normSq (W k 0), normz, fun _ ↦ Complex.normSq_nonneg _, ?_⟩
  intro i j
  have eq : (Vᴴ * V) j i = T i j := by
    rw [← gram]; exact (inner_matrix_col_col V V j i).symm
  rw [← eq, ← same, Matrix.mul_apply]; apply sum_congr rfl; intro k _
  rw [conjTranspose_apply, powers i, powers j, star_mul', Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]; ring


private abbrev entry (p : ℂ →₀ ℝ) (i j : ℕ) : ℂ :=
  ∑ z ∈ p.support, (p z : ℂ) * z ^ i * star (z ^ j)

private theorem aggregate {T : Mat n} (z : Fin (n + 1) → ℂ) (p : Fin (n + 1) → ℝ)
    (hz : ∀ k, ‖z k‖ = 1) (hp : ∀ k, 0 ≤ p k)
    (h : ∀ i j, T i j = ∑ k, (p k : ℂ) * z k ^ i.val * star (z k ^ j.val)) :
    ∃ w : ℂ →₀ ℝ, w.support.card ≤ n + 1 ∧ (∀ t ∈ w.support, ‖t‖ = 1 ∧ 0 < w t) ∧
      ∀ i j, T i j = entry w i.val j.val := by
  classical
  let s := univ.image z
  let f (t : ℂ) := ∑ k ∈ univ.filter (fun k ↦ z k = t), p k
  have outside (t : ℂ) (ht : f t ≠ 0) : t ∈ s := by
    by_contra hs; apply ht
    apply sum_eq_zero; intro k hk
    exact (hs (mem_image.mpr ⟨k, mem_univ _, (mem_filter.mp hk).2⟩)).elim
  let w := Finsupp.onFinset s f outside
  have sub : w.support ⊆ s := Finsupp.support_onFinset_subset
  refine ⟨w, ((card_le_card sub).trans card_image_le).trans_eq (by simp), ?_, ?_⟩
  · intro t ht; obtain ⟨k, _, rfl⟩ := mem_image.mp (sub ht)
    refine ⟨hz k, lt_of_le_of_ne ?_ (Finsupp.mem_support_iff.mp ht).symm⟩
    change 0 ≤ ∑ l ∈ univ.filter (fun l ↦ z l = z k), p l
    exact sum_nonneg fun l _ ↦ hp l
  · intro i j
    let g := fun k ↦ (p k : ℂ) * z k ^ i.val * star (z k ^ j.val)
    rw [h, ← sum_fiberwise_of_maps_to (t := s) (g := z) (fun k hk ↦ mem_image_of_mem z hk) g]
    change _ = ∑ t ∈ w.support, (w t : ℂ) * t ^ i.val * star (t ^ j.val)
    rw [sum_subset sub (by intro t _ ht; simp [Finsupp.notMem_support_iff.mp ht])]
    apply sum_congr rfl; intro t _
    change _ = (↑(∑ k ∈ univ.filter (fun k ↦ z k = t), p k) : ℂ) * _ * _
    rw [Complex.ofReal_sum, sum_mul, sum_mul]; apply sum_congr rfl; intro k hk
    dsimp only [g]; rw [(mem_filter.mp hk).2]

private theorem rank_atoms {T : Mat n} (w : ℂ →₀ ℝ) (hs : w.support.card ≤ n + 1)
    (hw : ∀ z ∈ w.support, 0 < w z) (eq : ∀ i j, T i j = entry w i.val j.val) :
    T.rank = w.support.card := by
  classical
  let r := w.support.card
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe w.support)).symm
  let z : Fin r → ℂ := fun k ↦ (e k).1
  let a : Fin r → ℂ := fun k ↦ ↑(Real.sqrt (w (z k)))
  have ha (k) : a k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw _ (e k).2)).ne'
  let V : Matrix (Fin (n + 1)) (Fin r) ℂ := fun i k ↦ z k ^ i.val * a k
  have vv : T = V * Vᴴ := by
    ext i j; rw [eq, Matrix.mul_apply]; unfold entry; rw [← sum_coe_sort]
    rw [← e.sum_comp]; apply sum_congr rfl; intro k _
    change (w (z k) : ℂ) * _ * _ = _ * star (z k ^ j.val * a k)
    have sq : a k * star (a k) = ↑(w (z k)) := by
      simp only [a, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (hw (z k) (e k).2).le)
    rw [← sq, star_mul']; change _ = z k ^ i.val * a k * _; ring
  have minor : V.submatrix (Fin.castLE hs) id = (vandermonde z)ᵀ * diagonal a := by
    ext i j; rw [Matrix.mul_diagonal]; rfl
  have hnz : ((vandermonde z)ᵀ * diagonal a).det ≠ 0 := by
    rw [det_mul, det_transpose, det_diagonal]; exact mul_ne_zero
      (det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective))
      (prod_ne_zero_iff.mpr fun k _ ↦ ha k)
  have lower := V.rank_submatrix_le (Fin.castLE hs) id
  rw [minor, rank_of_det_ne_zero hnz, Fintype.card_fin] at lower
  rw [vv, rank_self_mul_conjTranspose]; exact le_antisymm V.rank_le_width lower

private theorem unique_atoms {T : Mat n} (hT : T.rank < n + 1) (p q : ℂ →₀ ℝ)
    (sp : p.support.card = T.rank) (sq : q.support.card = T.rank)
    (up : ∀ z ∈ p.support, ‖z‖ = 1) (uq : ∀ z ∈ q.support, ‖z‖ = 1)
    (ep : ∀ i j, T i j = entry p i.val j.val) (eq : ∀ i j, T i j = entry q i.val j.val) :
    p = q := by
  classical
  let s := p.support ∪ q.support
  have subp : p.support ⊆ s := subset_union_left
  have subq : q.support ⊆ s := subset_union_right
  have size : s.card ≤ n + n := (card_union_le _ _).trans (by omega)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z : Fin s.card → ℂ := fun k ↦ (e k).1
  have unit (k) : ‖z k‖ = 1 := (mem_union.mp (e k).2).elim (up _) (uq _)
  have nonzero (k) : z k ≠ 0 := by intro h; simpa [h] using unit k
  let c : Fin s.card → ℂ := fun k ↦ ((p (z k) : ℂ) - q (z k)) / z k ^ n
  have moment (i j : Fin (n + 1)) :
      ∑ t ∈ s, ((p t : ℂ) - q t) * t ^ i.val * star (t ^ j.val) = 0 := by
    simp_rw [sub_mul]; rw [sum_sub_distrib, sub_eq_zero]
    rw [← sum_subset subp (fun t _ ht ↦ by simp [Finsupp.notMem_support_iff.mp ht]),
      ← sum_subset subq (fun t _ ht ↦ by simp [Finsupp.notMem_support_iff.mp ht])]
    exact (ep i j).symm.trans (eq i j)
  have coeff : c = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero (Subtype.val_injective.comp e.injective)
    intro m
    let i : Fin (n + 1) := ⟨m.val - n, by have := m.isLt; omega⟩
    let j : Fin (n + 1) := ⟨n - m.val, by omega⟩
    have ex : m.val + j.val = n + i.val := by dsimp [i, j]; omega
    have h := moment i j; rw [← sum_coe_sort, ← e.sum_comp] at h
    refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) h
    have un : z k * star (z k) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; norm_num
    have inv : star (z k) = (z k)⁻¹ := by
      rw [← mul_right_inj' (nonzero k), un, mul_inv_cancel₀ (nonzero k)]
    change c k * z k ^ m.val = ((p (z k) : ℂ) - q (z k)) * z k ^ i.val * star (z k ^ j.val)
    rw [star_pow, inv, inv_pow]; dsimp only [c]
    have power := congrArg (fun l : ℕ ↦ z k ^ l) ex
    simp only [pow_add] at power
    field_simp [nonzero]; linear_combination ((p (z k) : ℂ) - q (z k)) * power
  ext t; by_cases ht : t ∈ s
  · obtain ⟨k, hk⟩ := e.surjective ⟨t, ht⟩
    have iz : z k = t := congrArg Subtype.val hk
    have h := congrFun coeff k; change ((p (z k) : ℂ) - q (z k)) / z k ^ n = 0 at h
    rw [div_eq_zero_iff] at h
    have eq₀ := sub_eq_zero.mp (h.resolve_right (pow_ne_zero _ (nonzero k)))
    rw [iz] at eq₀; exact_mod_cast eq₀
  · rw [Finsupp.notMem_support_iff.mp (fun h ↦ ht (subp h)),
      Finsupp.notMem_support_iff.mp (fun h ↦ ht (subq h))]

end ToeplitzVandermonde

open ToeplitzVandermonde in
/-- **Carathéodory–Fejér decomposition of a rank-deficient positive Toeplitz matrix.**
Let $T$ be a complex Hermitian positive semidefinite Toeplitz matrix of order $n+1$ and rank
$r<n+1$. There is a unique set of $r$ distinct unit-circle nodes with positive weights such
that $T=\sum_z p_z v(z)v(z)^*$, where $v(z)_j=z^j$ for $0\le j\le n$. A finitely supported
weight function records the nodes and weights without choosing an order. Rank zero gives the
empty sum. Toeplitz structure is required of the real and imaginary parts separately.

Source: Z. Yang and L. Xie, *Frequency-selective Vandermonde decomposition of Toeplitz
matrices with applications*, Signal Processing 142 (2018), 157–167,
doi:10.1016/j.sigpro.2017.07.024; read in arXiv:1605.02431v3, §2, Theorem 1, equation (5),
pp. 4–5 (https://arxiv.org/pdf/1605.02431v3). They state the classical unrestricted-frequency
decomposition with uniqueness for deficient rank, attributing it to C. Carathéodory and
L. Fejér (1911) and to P. Stoica and R. L. Moses. Our node is their unit-circle exponential
and the empty-support convention at rank zero is verified here. -/
theorem existsUnique_vandermonde_of_posSemidef_toeplitz {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hT : T.PosSemidef)
    (hr : MetaMathlibExt.IsToeplitzMatrix (T.map Complex.re))
    (hi : MetaMathlibExt.IsToeplitzMatrix (T.map Complex.im)) (hs : T.rank < n + 1) :
    ∃! p : ℂ →₀ ℝ, p.support.card = T.rank ∧ (∀ z ∈ p.support, ‖z‖ = 1 ∧ 0 < p z) ∧
      ∀ i j, T i j = ∑ z ∈ p.support, (p z : ℂ) * z ^ i.val * star (z ^ j.val) := by
  classical
  obtain ⟨z, a, hz, ha, rep⟩ := rawAtoms T hT hr hi
  obtain ⟨p, card, pos, entry⟩ := aggregate z a hz ha rep
  have count := rank_atoms p card (fun t ht ↦ (pos t ht).2) entry
  refine ⟨p, ⟨count.symm, pos, entry⟩, ?_⟩
  rintro q ⟨cardq, posq, entryq⟩
  exact unique_atoms hs q p cardq count.symm (fun t ht ↦ (posq t ht).1)
    (fun t ht ↦ (pos t ht).1) entryq entry

end Matrix
