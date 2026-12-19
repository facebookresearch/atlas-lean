/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Support irreducibility and permutation matrices

An abstract nonempty cut is equivalent to a split into two contiguous nonempty blocks
after simultaneous permutation of the row and column indices.
-/

public section

namespace MetaMathlibExt.Matrix

private theorem permMatrix_conj_apply {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonAssocSemiring R] (σ : Equiv.Perm ι) (A : Matrix ι ι R) (i j : ι) :
    (σ.permMatrix R * A * (σ.permMatrix R).transpose) i j = A (σ i) (σ j) := by
  rw [Matrix.transpose_permMatrix]
  change (σ.toPEquiv.toMatrix * A * σ.symm.toPEquiv.toMatrix : Matrix ι ι R) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

open Classical in
private theorem exists_perm_of_cut {n : ℕ} (s : Set (Fin n)) (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) :
    ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
      ∀ i : Fin n, σ i ∈ s ↔ i.val < k := by
  let : Fintype s := (Set.toFinite s).fintype
  let : Fintype (↥sᶜ) := (Set.toFinite sᶜ).fintype
  let k := Fintype.card s
  let l := Fintype.card (↥sᶜ)
  have hk : 0 < k := Fintype.card_pos_iff.mpr (nonempty_subtype.mpr hs)
  have hl : 0 < l := Fintype.card_pos_iff.mpr (nonempty_subtype.mpr hsc)
  have hkl : k + l = n := by
    rw [← Fintype.card_fin n, ← Fintype.card_congr (Equiv.Set.sumCompl s), Fintype.card_sum]
  let σ : Equiv.Perm (Fin n) := (finCongr hkl.symm).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Fintype.equivFin s).symm
      (Fintype.equivFin (↥sᶜ)).symm).trans (Equiv.Set.sumCompl s)))
  refine ⟨σ, k, hk, by omega, fun i => ?_⟩
  by_cases hi : i.val < k
  · have he : finCongr hkl.symm i = Fin.castAdd l (⟨i.val, hi⟩ : Fin k) := Fin.ext rfl
    refine iff_of_true ?_ hi
    simp only [σ, Equiv.trans_apply, he, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    exact Subtype.property _
  · have hb : i.val - k < l := by have := i.isLt; omega
    have he : finCongr hkl.symm i = Fin.natAdd k (⟨i.val - k, hb⟩ : Fin l) := by
      apply Fin.ext
      change i.val = k + (i.val - k)
      omega
    refine iff_of_false ?_ hi
    simp only [σ, Equiv.trans_apply, he, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    exact ((Fintype.equivFin (↥sᶜ)).symm ⟨i.val - k, hb⟩).property

/-- **Support irreducibility and permuted block upper triangular forms, as a statement.**
A real or complex square matrix of positive dimension is support-irreducible exactly when
no permutation matrix makes it block upper triangular with two positive-size diagonal blocks.
The split `0 < k < n` gives blocks of sizes `k` and `n - k`. The reused support predicate means
that every vertex reaches every other along nonzero off-diagonal entries directed from row to
column, allowing paths of length zero; in particular every one-dimensional matrix qualifies.
The `RCLike` scalar interface includes both real and complex matrices, and `hn` retains the
source's nonempty finite dimension.

Sources: J. W. Demmel, Math 221 (Fall 2024), Lecture 12 (12 November), definition before
Theorem 2, <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>;
Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.3,
proof of Theorem 4.7, <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>. -/
theorem isSupportIrreducible_iff_no_permuted_zero_lower_block
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsSupportIrreducible A ↔
      ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, k ≤ i.val → j.val < k →
          (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0 := by
  classical
  rw [isSupportIrreducible_iff_cut]
  constructor
  · rintro h ⟨σ, k, hk, hkn, hz⟩
    let s : Set (Fin n) := {j | (σ.symm j).val < k}
    have hs : s.Nonempty := ⟨σ ⟨0, hn⟩, by simpa [s] using hk⟩
    have hsc : sᶜ.Nonempty := ⟨σ ⟨k, hkn⟩, by simp [s]⟩
    obtain ⟨i, hi, j, hj, hne⟩ := h s hs hsc
    change ¬ (σ.symm i).val < k at hi
    change (σ.symm j).val < k at hj
    have hzero := hz (σ.symm i) (σ.symm j) (Nat.le_of_not_gt hi) hj
    rw [permMatrix_conj_apply, σ.apply_symm_apply, σ.apply_symm_apply] at hzero
    exact hne hzero
  · intro h s hs hsc
    by_contra hzero
    obtain ⟨σ, k, hk, hkn, hσ⟩ := exists_perm_of_cut s hs hsc
    apply h
    refine ⟨σ, k, hk, hkn, fun i j hi hj => ?_⟩
    rw [permMatrix_conj_apply]
    by_contra hne
    exact hzero ⟨σ i, fun hsi => (Nat.not_lt_of_ge hi) ((hσ i).mp hsi),
      σ j, (hσ j).mpr hj, hne⟩

end MetaMathlibExt.Matrix
