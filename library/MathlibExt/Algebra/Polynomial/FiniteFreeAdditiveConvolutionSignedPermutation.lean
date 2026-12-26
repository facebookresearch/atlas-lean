/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-!
# The signed-permutation average for finite free additive convolution

Averaging over diagonal signs eliminates terms of a principal determinant in which the
row and column index sets from the second matrix differ. Averaging over permutations
then makes its surviving principal minors uniform among minors of the same size.
-/

open Finset Matrix
open scoped Matrix

namespace Polynomial

private def diagonalSign (b : Bool) : ℂ := if b then 1 else -1

private lemma diagonalSign_sq (b : Bool) : diagonalSign b * diagonalSign b = 1 := by
  cases b <;> simp [diagonalSign]

private lemma diagonalSign_not (b : Bool) : diagonalSign (!b) = -diagonalSign b := by
  cases b <;> simp [diagonalSign]

private def signedMatrix {α : Type*} (s : α → Bool) (B : Matrix α α ℂ) : Matrix α α ℂ :=
  fun i j ↦ (diagonalSign (s i) * diagonalSign (s j)) * B i j

private lemma signedPerm_conj {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (s : α → Bool) (p : Equiv.Perm α) :
    let Q := Matrix.diagonal (fun i ↦ diagonalSign (s i)) * p.permMatrix ℂ
    Q * B * Qᴴ = signedMatrix s (B.submatrix p p) := by
  have hd : (Matrix.diagonal (fun i ↦ diagonalSign (s i)))ᴴ =
      Matrix.diagonal (fun i ↦ diagonalSign (s i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      cases hs : s i <;> simp [diagonalSign, hs]
    · simp [Matrix.diagonal, h, Ne.symm h]
  dsimp only
  rw [Matrix.conjTranspose_mul, hd, Matrix.conjTranspose_permMatrix]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_assoc (Matrix.diagonal _)]
  have hp : p.permMatrix ℂ * B * (p⁻¹).permMatrix ℂ = B.submatrix p p := by
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hp]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, signedMatrix, Matrix.submatrix_apply]
  ring

-- Flip one coordinate that occurs in only one of the two sign products.
private lemma sum_sign_products {α : Type*} [Fintype α] [DecidableEq α]
    (t u : Finset α) (hcard : t.card = u.card) :
    (∑ s : α → Bool, (∏ i ∈ t, diagonalSign (s i)) * ∏ i ∈ u, diagonalSign (s i)) =
      if t = u then (Fintype.card (α → Bool) : ℂ) else 0 := by
  classical
  split_ifs with h
  · subst u
    simp [← Finset.prod_mul_distrib, diagonalSign_sq]
  · have hn : ¬ t ⊆ u := fun hsub ↦ h (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    rw [Finset.subset_iff] at hn
    push Not at hn
    obtain ⟨a, hat, hau⟩ := hn
    let e : (α → Bool) ≃ (α → Bool) :=
      Equiv.piCongrRight (fun i ↦ if i = a then Equiv.swap false true else Equiv.refl Bool)
    have he (s : α → Bool) (i : α) : e s i = if i = a then !(s i) else s i := by
      by_cases hi : i = a
      · subst i
        cases hs : s a <;> simp [e, hs]
      · simp [e, hi]
    let f (s : α → Bool) := (∏ i ∈ t, diagonalSign (s i)) * ∏ i ∈ u, diagonalSign (s i)
    have hf (s : α → Bool) : f (e s) = -f s := by
      have hv (v : Finset α) (ha : a ∉ v) :
          (∏ i ∈ v, diagonalSign (e s i)) = ∏ i ∈ v, diagonalSign (s i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hia : i ≠ a := fun hia ↦ ha (hia ▸ hi)
        simp [he, hia]
      dsimp only [f]
      rw [← Finset.prod_erase_mul _ _ hat, ← Finset.prod_erase_mul _ _ hat,
        hv _ (Finset.notMem_erase _ _), hv u hau, he, ite_eq_left rfl, diagonalSign_not]
      simp
    change (∑ s, f s) = 0
    have hsum := e.sum_comp f
    simp only [hf, Finset.sum_neg_distrib] at hsum
    exact neg_eq_self.mp hsum

private def blockedColumns {ι : Type*} [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (t : Finset ι) : Matrix ι ι ℂ :=
  fun i j ↦ if i ∈ t ↔ j ∈ t then (if j ∈ t then B i j else A i j) else 0

private def principalMinor {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) (s : Finset ι) : ℂ :=
  (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

private lemma blockedColumns_det {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A B : Matrix ι ι ℂ) (t : Finset ι) :
    (blockedColumns A B t).det = principalMinor A tᶜ * principalMinor B t := by
  classical
  let e₀ : {i : ι // i ∉ t} ≃ (↑tᶜ : Type _) :=
    Equiv.subtypeEquiv (Equiv.refl ι) (fun i ↦ (Finset.mem_compl (a := i)).symm)
  let e : (↑t : Type _) ⊕ (↑tᶜ : Type _) ≃ ι :=
    ((Equiv.refl _).sumCongr e₀.symm).trans (Equiv.sumCompl (· ∈ t))
  have hi (i : t) : e (Sum.inl i) = i := rfl
  have hj (j : (↑tᶜ : Type _)) : e (Sum.inr j) = j := rfl
  rw [← Matrix.det_submatrix_equiv_self e]
  have hb : (blockedColumns A B t).submatrix e e = Matrix.fromBlocks
      (B.submatrix (Subtype.val : t → ι) (Subtype.val : t → ι)) 0 0
      (A.submatrix (Subtype.val : (↑tᶜ : Type _) → ι) (Subtype.val : (↑tᶜ : Type _) → ι)) := by
    ext (i | i) (j | j) <;>
      simp [blockedColumns, hi, hj, i.property, j.property, Finset.mem_compl.mp]
  rw [hb, Matrix.det_fromBlocks_zero₂₁]
  exact mul_comm _ _

private lemma perm_map_eq_iff {ι : Type*} (t : Finset ι) (p : Equiv.Perm ι) :
    t.map p.toEmbedding = t ↔ ∀ i, p i ∈ t ↔ i ∈ t := by
  constructor
  · intro h i
    conv_lhs => rw [← h]
    simp
  · intro h
    ext i
    simpa only [Finset.mem_map_equiv, Equiv.apply_symm_apply] using (h (p.symm i)).symm

private lemma block_product {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A B : Matrix ι ι ℂ) (t : Finset ι) (p : Equiv.Perm ι) :
    (∏ i, blockedColumns A B t (p i) i) =
      if t.map p.toEmbedding = t then (∏ i ∈ t, B (p i) i) * ∏ i ∈ tᶜ, A (p i) i else 0 := by
  classical
  unfold blockedColumns
  rw [Fintype.prod_ite_zero]
  simp only [← perm_map_eq_iff t p]
  congr 1
  simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff,
    Finset.compl_eq_univ_sdiff] using
    (Finset.prod_ite (s := Finset.univ) (p := (· ∈ t)) (fun i ↦ B (p i) i) (fun i ↦ A (p i) i))

private lemma sum_twisted_product {ι α : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq α] [Fintype α] (e : ι ↪ α) (A B : Matrix ι ι ℂ)
    (t : Finset ι) (p : Equiv.Perm ι) :
    (∑ s : α → Bool, (∏ i ∈ t, signedMatrix (s ∘ e) B (p i) i) * ∏ i ∈ tᶜ, A (p i) i) =
      (Fintype.card (α → Bool) : ℂ) * ∏ i, blockedColumns A B t (p i) i := by
  classical
  have hmap : (t.map (p.toEmbedding.trans e) = t.map e) ↔ t.map p.toEmbedding = t := by
    rw [← Finset.map_map]
    exact (Finset.map_injective e).eq_iff
  have hs : (∑ s : α → Bool, (∏ i ∈ t, diagonalSign (s (e (p i)))) *
      ∏ i ∈ t, diagonalSign (s (e i))) =
      if t.map p.toEmbedding = t then (Fintype.card (α → Bool) : ℂ) else 0 := by
    simpa only [Finset.prod_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hmap] using
      (sum_sign_products (t.map (p.toEmbedding.trans e)) (t.map e) (by simp))
  simp only [signedMatrix, Function.comp_apply, Finset.prod_mul_distrib, ← Finset.sum_mul,
    hs, block_product]
  split_ifs <;> simp [mul_assoc]

private lemma sum_det_signedMatrix {ι α : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq α] [Fintype α] (e : ι ↪ α) (A B : Matrix ι ι ℂ) :
    (∑ s : α → Bool, (A + signedMatrix (s ∘ e) B).det) =
      (Fintype.card (α → Bool) : ℂ) * ∑ t : Finset ι, (blockedColumns A B t).det := by
  classical
  simp only [Matrix.det_apply', Matrix.add_apply]
  simp_rw [add_comm (A _ _), Fintype.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset ι)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, sum_twisted_product, mul_left_comm]

-- A principal minor of a reindexed matrix is the minor on the image of its index set.
private lemma principalMinor_submatrix {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B : Matrix α α ℂ) (e : ι ↪ α) (t : Finset ι) :
    principalMinor (B.submatrix e e) t = principalMinor B (t.map e) := by
  unfold principalMinor
  rw [← Matrix.det_submatrix_equiv_self (t.equivMap e), Matrix.submatrix_submatrix,
    Matrix.submatrix_submatrix]
  rfl

private lemma sum_perm_principalMinor {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (t : Finset α) :
    (∑ p : Equiv.Perm α, principalMinor B (t.map p.toEmbedding)) =
      (Fintype.card (Equiv.Perm α) : ℂ) *
        ((∑ u ∈ (Finset.univ : Finset α).powersetCard t.card, principalMinor B u) /
          (Fintype.card α).choose t.card) := by
  classical
  let U := (Finset.univ : Finset α).powersetCard t.card
  let f (p : Equiv.Perm α) (u : Finset α) := principalMinor B (u.map p.toEmbedding)
  have hmap (p : Equiv.Perm α) (u : Finset α) (hu : u ∈ U) : u.map p.toEmbedding ∈ U := by
    simpa [U] using (Finset.mem_powersetCard.mp hu).2
  have hrow (p : Equiv.Perm α) : (∑ u ∈ U, f p u) = ∑ u ∈ U, principalMinor B u := by
    refine Finset.sum_nbij' (fun u ↦ u.map p.toEmbedding) (fun u ↦ u.map p.symm.toEmbedding)
      (hmap p) (hmap p.symm) ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      ext i
      simp [Finset.mem_map_equiv]
    · intro u _
      ext i
      simp [Finset.mem_map_equiv]
  have hcol (u : Finset α) (hu : u ∈ U) : (∑ p, f p u) = ∑ p, f p t := by
    obtain ⟨q, hq⟩ := Equiv.Perm.exists_map_finset_eq _ _ (Finset.mem_powersetCard.mp hu).2.symm
    rw [← Equiv.sum_comp (Equiv.mulRight q) (fun p ↦ f p t)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change principalMinor B (u.map p.toEmbedding) = principalMinor B (t.map (p * q).toEmbedding)
    rw [← hq, Finset.map_map]
    rfl
  have hc : ((Fintype.card α).choose t.card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa using t.card_le_univ)).ne'
  change (∑ p, f p t) = _ * ((∑ u ∈ U, principalMinor B u) / _)
  rw [← mul_div_assoc, eq_div_iff_mul_eq hc,
    mul_comm (∑ p, f p t) (↑((Fintype.card α).choose t.card) : ℂ)]
  calc
    _ = ∑ u ∈ U, ∑ p, f p u := by
      rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ]
    _ = ∑ p, ∑ u ∈ U, f p u := Finset.sum_comm
    _ = _ := by simp [hrow, nsmul_eq_mul]

private def minorSum {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset α).powersetCard k, principalMinor A s

-- Replace the subset of a minor's index type by an actual subset of the ambient indices.
private lemma sum_minor_subsets {α : Type*} [DecidableEq α]
    (A : Matrix α α ℂ) (s : Finset α) (g : ℕ → ℂ) :
    (∑ t : Finset s, principalMinor (A.submatrix Subtype.val Subtype.val) tᶜ * g t.card) =
      ∑ a ∈ s.powerset, principalMinor A a * g (s.card - a.card) := by
  classical
  let e : s ↪ α := Function.Embedding.subtype (· ∈ s)
  refine Finset.sum_nbij' (fun t : Finset s ↦ tᶜ.map e) (fun a : Finset α ↦ (a.subtype (· ∈ s))ᶜ)
    ?_ (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro t _
    exact Finset.mem_powerset.mpr fun i hi ↦ Finset.property_of_mem_map_subtype _ hi
  · intro t _
    have ht : ((tᶜ.map e).subtype (· ∈ s)) = tᶜ := by
      apply Finset.map_injective e
      exact Finset.subtype_map_of_mem fun i hi ↦ Finset.property_of_mem_map_subtype _ hi
    simp [ht]
  · intro a ha
    rw [compl_compl]
    exact Finset.subtype_map_of_mem fun i hi ↦ (Finset.mem_powerset.mp ha) hi
  · intro t _
    change principalMinor (A.submatrix e e) tᶜ * g t.card =
      principalMinor A (tᶜ.map e) * g (s.card - (tᶜ.map e).card)
    rw [principalMinor_submatrix _ e, Finset.card_map, Finset.card_compl, Fintype.card_coe,
      Nat.sub_sub_self (by simpa using t.card_le_univ)]

private lemma sum_nested_minors {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (k : ℕ) (g : ℕ → ℂ) :
    (∑ s ∈ (Finset.univ : Finset α).powersetCard k,
        ∑ a ∈ s.powerset, principalMinor A a * g (s.card - a.card)) =
      ∑ ij ∈ Finset.antidiagonal k,
        ((Fintype.card α - ij.1).choose ij.2 : ℂ) * minorSum A ij.1 * g ij.2 := by
  classical
  have hexp (s : Finset α) (hs : s ∈ (Finset.univ : Finset α).powersetCard k) :
      (∑ a ∈ s.powerset, principalMinor A a * g (s.card - a.card)) =
        ∑ i ∈ Finset.range (k + 1), ∑ a ∈ s.powersetCard i, principalMinor A a * g (k - i) := by
    rw [Finset.sum_powerset, (Finset.mem_powersetCard.mp hs).2]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_powersetCard.mp ha).2]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_nbij' (fun i ↦ (i, k - i)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_ ?_
  · intro i hi
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · intro ij hij
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact Finset.mem_range.mpr (by omega)
  · rintro ⟨i, j⟩ hij
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro i hi
    let U := (Finset.univ : Finset α).powersetCard k
    let V := (Finset.univ : Finset α).powersetCard i
    have hfilter (s : Finset α) : s.powersetCard i = V.filter (· ⊆ s) := by
      ext a
      simp only [V, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      exact and_comm
    change (∑ s ∈ U, ∑ a ∈ s.powersetCard i, _) = _ * minorSum A i * g (k - i)
    simp_rw [hfilter, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, Finset.sum_const]
    unfold minorSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hac := (Finset.mem_powersetCard.mp ha).2
    have hle : a.card ≤ k := hac ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Finset.card_filter_powersetCard_subset a _ _ (Finset.subset_univ _) hle, Finset.card_univ,
      hac, nsmul_eq_mul, mul_assoc]

private lemma sum_minorSum_signs {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (m : ℕ) :
    (∑ b : α → Bool, minorSum (A + signedMatrix b B) m) =
      (Fintype.card (α → Bool) : ℂ) *
        ∑ s ∈ (Finset.univ : Finset α).powersetCard m, ∑ t : Finset s,
          principalMinor (A.submatrix Subtype.val Subtype.val) tᶜ *
            principalMinor (B.submatrix Subtype.val Subtype.val) t := by
  classical
  unfold minorSum
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e : s ↪ α := Function.Embedding.subtype (· ∈ s)
  change (∑ b : α → Bool, ((A + signedMatrix b B).submatrix e e).det) = _
  have h (b : α → Bool) : (A + signedMatrix b B).submatrix e e =
      A.submatrix e e + signedMatrix (b ∘ e) (B.submatrix e e) := rfl
  simp_rw [h, sum_det_signedMatrix, blockedColumns_det]
  rfl

-- Average the surviving B-minor, then count the extensions of the A-index set.
private lemma sum_minorSum_signedPerm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    (∑ p : Equiv.Perm (Fin d), ∑ b : Fin d → Bool,
        minorSum (A + signedMatrix b (B.submatrix p p)) m) =
      ((Fintype.card (Fin d → Bool) : ℂ) * (Fintype.card (Equiv.Perm (Fin d)) : ℂ)) *
        ∑ ij ∈ Finset.antidiagonal m,
          ((d - ij.1).choose ij.2 : ℂ) * minorSum A ij.1 *
            (minorSum B ij.2 / (d.choose ij.2 : ℂ)) := by
  classical
  simp_rw [sum_minorSum_signs, ← Finset.mul_sum]
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  trans ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard m, ∑ t : Finset s,
      principalMinor (A.submatrix Subtype.val Subtype.val) tᶜ *
        ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) * (minorSum B t.card / (d.choose t.card : ℂ)))
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    let e : s ↪ Fin d := Function.Embedding.subtype (· ∈ s)
    have h (p : Equiv.Perm (Fin d)) :
        principalMinor ((B.submatrix p p).submatrix e e) t =
          principalMinor B ((t.map e).map p.toEmbedding) := by
      rw [principalMinor_submatrix _ e]
      exact principalMinor_submatrix B p.toEmbedding _
    change (∑ p : Equiv.Perm (Fin d), principalMinor ((B.submatrix p p).submatrix e e) t) = _
    simp_rw [h]
    rw [sum_perm_principalMinor]
    simp [minorSum]
  · simp_rw [mul_left_comm (principalMinor _ _), ← Finset.mul_sum]
    congr 1
    have h (s : Finset (Fin d)) :=
      sum_minor_subsets A s (fun j ↦ minorSum B j / (d.choose j : ℂ))
    simp_rw [h]
    simpa only [Fintype.card_fin] using
      (sum_nested_minors A m (fun j ↦ minorSum B j / (d.choose j : ℂ)))

private lemma coeff_convolution_of_le {d k : ℕ} (p q : ℂ[X]) (hk : k ≤ d) :
    (finiteFreeAdditiveConvolution d p q).coeff k =
      ∑ ij ∈ Finset.antidiagonal (d - k),
        ((Nat.factorial (d - ij.1) : ℂ) * (Nat.factorial (d - ij.2) : ℂ) /
          ((Nat.factorial d : ℂ) * (Nat.factorial k : ℂ))) *
          p.coeff (d - ij.1) * q.coeff (d - ij.2) := by
  classical
  unfold finiteFreeAdditiveConvolution
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (d - k)]
  · simp [Nat.sub_sub_self hk]
  · intro j hj hne
    have hne' : k ≠ d - j := by
      have hj' := Finset.mem_range.mp hj
      omega
    simp [hne']
  · simp [Nat.sub_le d k]

private lemma coeff_convolution_of_lt {d k : ℕ} (p q : ℂ[X]) (hk : d < k) :
    (finiteFreeAdditiveConvolution d p q).coeff k = 0 := by
  unfold finiteFreeAdditiveConvolution
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h : k ≠ d - j := by omega
  simp [h]

private lemma choose_ratio {d i j k : ℕ} (h : i + j + k = d) :
    ((d - i).choose j : ℂ) / (d.choose j : ℂ) =
      ((Nat.factorial (d - i) : ℂ) * (Nat.factorial (d - j) : ℂ) /
        ((Nat.factorial d : ℂ) * (Nat.factorial k : ℂ))) := by
  have hn (a : ℕ) : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hij : d - i - j = k := by omega
  rw [Nat.cast_choose ℂ (show j ≤ d - i by omega), Nat.cast_choose ℂ (show j ≤ d by omega), hij]
  field_simp [hn]

/-- **Finite free additive convolution as a signed-permutation average.** For complex matrices
$A$ and $B$ of size $d$, the finite free additive convolution of their characteristic polynomials
is the average of the characteristic polynomials of $A + QBQ^*$ over signed permutation matrices
$Q$. The average is coefficientwise over independent uniform diagonal signs and a uniform
permutation.

Source: Marcus, Spielman, and Srivastava, [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2),
Theorem 2.10 and Lemma 2.6. -/
public theorem finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        let Q : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
        (A + Q * B * Qᴴ).charpoly.coeff k) /
        (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ) := by
  classical
  by_cases hk : k ≤ d
  · let m := d - k
    have hmk : d - m = k := Nat.sub_sub_self hk
    have hm : m ≤ d := Nat.sub_le ..
    have hc (M : Matrix (Fin d) (Fin d) ℂ) (i : ℕ) (hi : i ≤ d) :
        M.charpoly.coeff (d - i) = (-1 : ℂ) ^ i * minorSum M i := by
      simpa only [Fintype.card_fin, minorSum, principalMinor] using
        M.charpoly_coeff_eq_sum_minors i (by simpa using hi)
    have hC (M : Matrix (Fin d) (Fin d) ℂ) :
        M.charpoly.coeff k = (-1 : ℂ) ^ m * minorSum M m := hmk ▸ hc M m hm
    have h₁ : (Fintype.card (Fin d → Bool) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h₂ : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [coeff_convolution_of_le _ _ hk]
    change _ = (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
      let Q := Matrix.diagonal (fun i ↦ diagonalSign (s.1 i)) * s.2.permMatrix ℂ
      (A + Q * B * Qᴴ).charpoly.coeff k) / _
    simp_rw [signedPerm_conj B, hC, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm, sum_minorSum_signedPerm, Fintype.card_prod,
      Nat.cast_mul, mul_left_comm, mul_div_cancel_left₀ _ (mul_ne_zero h₁ h₂), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hs : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : ij.1 ≤ d := by omega
    have hj : ij.2 ≤ d := by omega
    have hijk : ij.1 + ij.2 + k = d := by dsimp [m] at hs; omega
    rw [hc A _ hi, hc B _ hj, ← hs, pow_add, ← choose_ratio hijk]
    ring
  · have hk' : d < k := Nat.lt_of_not_ge hk
    rw [coeff_convolution_of_lt _ _ hk']
    have h (M : Matrix (Fin d) (Fin d) ℂ) : M.charpoly.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simpa using hk'
    simp [h]

end Polynomial
