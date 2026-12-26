/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Hamming codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49.
-/

public section

namespace Cslib.CodingTheory.ProjectiveHamming

open Matrix Module Finset LinearCode
open scoped LinearAlgebra.Projectivization

variable (F : Type*) [Field F] [Finite F]

/-- **Projective block length.** There is one position for each line through zero in $F^r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49. -/
@[expose] noncomputable def length (r : ℕ) := Nat.card (ℙ F (Fin r → F))

private noncomputable abbrev lineAt (r : ℕ) : Fin (length F r) ≃ ℙ F (Fin r → F) :=
  (Finite.equivFin _).symm

omit [Finite F] in
private theorem exists_normalized {r : ℕ} (P : ℙ F (Fin r → F)) :
    ∃ w : Fin r → F, (∃ i, w i = 1 ∧ ∀ j < i, w j = 0) ∧ ∃ a : F, w = a • P.rep := by
  classical
  let s := univ.filter fun i ↦ P.rep i ≠ 0
  obtain ⟨k,hk⟩ := Function.ne_iff.mp P.rep_ne_zero
  have hs : s.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let i := s.min' hs
  have hi := (mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(P.rep i)⁻¹ • P.rep, ⟨i, inv_mul_cancel₀ hi, fun j hj ↦ ?_⟩, _, rfl⟩
  have hzero : P.rep j = 0 := by
    by_contra hne
    exact hj.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,hne⟩))
  simp [Pi.smul_apply, hzero]

/-- **Projective check matrix.** Number the lines in $F^r$ and use the vector with leading
nonzero entry $1$ on each line as the corresponding column.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49 (up to column order). -/
noncomputable def parityCheck (r : ℕ) : Matrix (Fin r) (Fin (length F r)) F :=
  fun i j ↦ (exists_normalized F (lineAt F r j)).choose i

/-- **Column normalization.** Each check column is zero before some index at which it is one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49. -/
theorem column_normalized {r : ℕ} (j : Fin (length F r)) :
    ∃ i, parityCheck F r i j = 1 ∧ ∀ k < i, parityCheck F r k j = 0 :=
  (exists_normalized F (lineAt F r j)).choose_spec.1

private theorem col_ne {r : ℕ} (j : Fin (length F r)) : (parityCheck F r).col j ≠ 0 := by
  obtain ⟨i,hi,_⟩ := column_normalized F j
  intro h
  exact one_ne_zero (hi.symm.trans (congrFun h i))

private theorem mk_col {r : ℕ} (j : Fin (length F r)) :
    Projectivization.mk F ((parityCheck F r).col j) (col_ne F j) = lineAt F r j := by
  let P := lineAt F r j
  obtain ⟨a, ha⟩ := (exists_normalized F P).choose_spec.2
  exact ((Projectivization.mk_eq_mk_iff' F _ _ _ P.rep_ne_zero).mpr ⟨a,ha.symm⟩).trans P.mk_rep

/-- **Exhaustion of projective directions.** A nonzero syndrome $v$ belongs to precisely one
column line: for a unique position $j$, a scalar multiple of column $j$ equals $v$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49 (projective column indexing). -/
theorem existsUnique_column {r : ℕ} (v : Fin r → F) (hv : v ≠ 0) :
    ∃! j : Fin (length F r), ∃ a : F, a • (parityCheck F r).col j = v := by
  let j := (lineAt F r).symm (Projectivization.mk F v hv)
  have hj : Projectivization.mk F v hv = lineAt F r j := ((lineAt F r).apply_symm_apply _).symm
  refine ⟨j, (Projectivization.mk_eq_mk_iff' F _ _ hv (col_ne F j)).mp ((mk_col F j).symm ▸ hj), ?_⟩
  intro k hk
  apply (lineAt F r).injective
  rw [← hj, ← mk_col F k]
  exact ((Projectivization.mk_eq_mk_iff' F _ _ hv (col_ne F k)).mpr hk).symm

/-- **Hamming code.** A word is accepted when its coordinates, used as coefficients of the
projective columns, sum to the zero syndrome.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21, p. 49. -/
@[expose] noncomputable def code (r : ℕ) : LinearCode F (Fin (length F r)) :=
  ofParityCheck (parityCheck F r)

/-- **Number of columns.** For $q=|F|$, the block length is $(q^r-1)/(q-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21(1), p. 49 for $r\ge1$; this formula also
covers $r=0$. -/
theorem length_eq (r : ℕ) : length F r = (Nat.card F ^ r - 1) / (Nat.card F - 1) := by
  simpa only [length, Nat.card_fun, Nat.card_fin] using Projectivization.card'' F (Fin r → F)

private theorem one_error [DecidableEq F] {r : ℕ} (v : Fin r → F) :
    ∃ w, syndrome (parityCheck F r) w = v ∧ hammingNorm w ≤ 1 := by
  classical
  let H := parityCheck F r
  by_cases hz : v = 0
  · exact ⟨0, by simp [syndrome,hz], by simp⟩
  obtain ⟨j, ⟨a,ha⟩, _⟩ := existsUnique_column F v hz
  refine ⟨a • Pi.single j 1, ?_, ?_⟩
  · change H.mulVecLin (a • _) = _
    rw [map_smul, mulVecLin_apply, mulVec_single_one, ha]
  · calc hammingNorm (a • (Pi.single j (1 : F))) ≤ ({j} : Finset _).card := by
           apply card_le_card
           intro i hi
           by_contra h
           have hij : i ≠ j := fun e ↦ h (mem_singleton.mpr e)
           exact (mem_filter.mp hi).2 (by simp [Pi.smul_apply, hij])
         _ = 1 := card_singleton _

private theorem rank_parityCheck (r : ℕ) : (parityCheck F r).rank = r := by
  classical
  have h : Function.Surjective (parityCheck F r).mulVecLin := fun v ↦
    let ⟨w,hw,_⟩ := one_error F v; ⟨w,hw⟩
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr h, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Dimension.** With $n$ projective columns and $r$ syndrome coordinates, the code has
$n-r$ information symbols.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21(2), p. 49 for $r\ge1$; this formula also
covers $r=0$. -/
theorem finrank_code (r : ℕ) : finrank F (code F r) = length F r - r := by
  rw [code, finrank_ofParityCheck, rank_parityCheck, Fintype.card_fin]

private theorem three_le [DecidableEq F] (r : ℕ) : (3 : ℕ∞) ≤ (code F r).minDist := by
  classical
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro w hw hne
  suffices 3 ≤ hammingNorm w by exact_mod_cast this
  by_contra! hsmall
  let s := univ.filter fun j ↦ w j ≠ 0
  have hs : s.card = hammingNorm w := rfl
  have hpos := hammingNorm_pos_iff.mpr hne
  have check : ∑ j ∈ s, w j • (parityCheck F r).col j = 0 := by
    rw [sum_subset (subset_univ s) (fun j _ hj ↦ by
      have : w j = 0 := by simpa [s] using hj
      rw [this, zero_smul])]
    funext i
    have hv := congrFun (mem_ofParityCheck.mp hw) i
    simpa only [syndrome, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm,
      Matrix.col, Matrix.transpose_apply] using hv
  have hsize : s.card = 1 ∨ s.card = 2 := by omega
  rcases hsize with h | h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have hwi : w i ≠ 0 := (mem_filter.mp (hi ▸ mem_singleton_self i : i ∈ s)).2
    rw [hi,sum_singleton] at check
    exact smul_ne_zero hwi (col_ne F i) check
  · obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h
    have hwi : w i ≠ 0 := (mem_filter.mp (show i ∈ s by rw [he]; simp)).2
    have indep : LinearIndependent F ![(parityCheck F r).col i, (parityCheck F r).col j] := by
      apply linearIndependent_fin2.mpr
      refine ⟨col_ne F j, fun a ha ↦ hij ((lineAt F r).injective ?_)⟩
      rw [← mk_col F i, ← mk_col F j]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨a,ha⟩
    rw [he, sum_pair hij] at check
    exact hwi ((LinearIndependent.pair_iff.mp indep _ _ check).1)

/-- **Minimum distance.** For redundancy $r\ge2$, three positions suffice for a nonzero
codeword and no smaller support does.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.21(3), p. 49 (distance statement restricted to
$r\ge2$). -/
theorem minDist_code [DecidableEq F] (r : ℕ) (hr : 2 ≤ r) : (code F r).minDist = 3 := by
  classical
  apply le_antisymm _ (three_le F r)
  have hn : 2 ≤ length F r := hr.trans (by simpa only [rank_parityCheck, Fintype.card_fin] using
    (parityCheck F r).rank_le_card_width)
  let i : Fin (length F r) := ⟨0, by omega⟩
  let j : Fin (length F r) := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let w (k : Fin (length F r)) : F := if k ∈ ({i,j} : Finset _) then 1 else 0
  have hw : hammingNorm w = 2 := by
    have heq : univ.filter (fun k ↦ w k ≠ 0) = {i,j} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, w]
      split_ifs with h
      · exact iff_of_true one_ne_zero h
      · exact iff_of_false (not_not_intro rfl) h
    change (univ.filter fun k ↦ w k ≠ 0).card = 2
    rw [heq, card_pair hij]
  obtain ⟨e, he, he₁⟩ := one_error F (syndrome (parityCheck F r) w)
  have hc : w-e ∈ code F r := mem_ofParityCheck.mpr (by rw [syndrome_sub, he, sub_self])
  have hne : w-e ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h,hw] at he₁; omega
  have hwt : hammingNorm (w-e) ≤ 3 := (hammingNorm_sub_le w e).trans (by omega)
  rw [minDist_eq_minWeight]
  exact (minWeight_le hc hne).trans (by exact_mod_cast hwt)

end Cslib.CodingTheory.ProjectiveHamming
