/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.List.NodupEquivFin
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions

/-!
# One-line notations of permutations as lists

The one-line notation `List.ofFn σ` of a permutation `σ` of `Fin n` lists every element of `Fin n`
once (`ofFn_perm_finRange`), and every such list is the one-line notation of a permutation
(`permOfList`). This file also proves that filtering a one-line notation by the range of a strictly
increasing map gives an occurrence of a pattern (`hasPattern_of_filter_eq_map`), that the number of
inversions of a list (`listInv`) is `permInversionCount` on one-line notations
(`listInv_map_val_ofFn`) and how it behaves under concatenation and splitting, and that a
permutation and its complement `Fin.revPerm * σ` have `n - 1` descents together.
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

/-! ### One-line notations -/

theorem ofFn_perm_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn σ).Perm (List.finRange n) :=
  List.ofFn_eq_map ▸ σ.map_finRange_perm

-- A sorted list that lists every element of `Fin N` once is `List.finRange N`.
theorem eq_finRange_of_isChain {N : ℕ} {l : List (Fin N)} (hp : l.Perm (List.finRange N))
    (hc : l.IsChain (· ≤ ·)) : l = List.finRange N :=
  List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    (List.isChain_iff_pairwise.1 hc) ((List.pairwise_lt_finRange N).imp le_of_lt) hp

theorem listDescents_filter_finRange {N : ℕ} (p : Fin N → Bool) :
    listDescents ((List.finRange N).filter p) = 0 :=
  (listDescents_eq_zero_iff _).2
    (((List.pairwise_lt_finRange N).filter p).isChain.imp fun _ _ h => h.le)

-- Filtering the identity by the range of a strictly increasing map lists that range in order.
theorem filter_mem_range_finRange {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) :
    (List.finRange n).filter (fun x => decide (x ∈ Set.range f)) = (List.finRange m).map f := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd h₁ (asymm h₂))
    ((List.pairwise_lt_finRange n).filter _)
    ((List.pairwise_map.2 ((List.pairwise_lt_finRange m).imp fun h => hf h))) ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
    ((List.nodup_finRange m).map hf.injective)).2 fun x => ?_
  simp [Set.mem_range]

-- The permutation of `Fin N` whose one-line notation is `l`, a list of the elements of `Fin N`.
def permOfList {N : ℕ} (l : List (Fin N)) (hp : l.Perm (List.finRange N)) : Equiv.Perm (Fin N) :=
  (finCongr (hp.length_eq.trans List.length_finRange)).symm.trans
    ((hp.nodup_iff.2 (List.nodup_finRange N)).getEquivOfForallMemList l
      fun x => hp.mem_iff.2 (List.mem_finRange x))

theorem ofFn_permOfList {N : ℕ} (l : List (Fin N)) (hp : l.Perm (List.finRange N)) :
    List.ofFn (permOfList l hp) = l := by
  refine List.ext_getElem (by simp [hp.length_eq]) fun i h₁ h₂ => ?_
  simp [permOfList, List.Nodup.getEquivOfForallMemList]

-- A filter of the one-line notation of `σ` that lists the range of a strictly increasing `f` as
-- `f` maps the one-line notation of `π` is an occurrence of `π` in `σ`.
theorem hasPattern_of_filter_eq_map {n m : ℕ} {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin m)}
    {f : Fin m → Fin n} (hf : StrictMono f)
    (h : (List.ofFn σ).filter (fun x => decide (x ∈ Set.range f)) = (List.ofFn π).map f) :
    HasPattern σ π := by
  obtain ⟨e, he, hl⟩ := exists_strictMono_of_sublist_ofFn σ (List.filter_sublist (l := List.ofFn σ)
    (p := fun x => decide (x ∈ Set.range f)))
  have hlen : ((List.ofFn σ).filter (fun x => decide (x ∈ Set.range f))).length = m := by
    rw [h]; simp
  refine ⟨fun i => e (Fin.cast hlen.symm i), fun i j hij => he hij, fun i j => ?_⟩
  have key : ∀ i : Fin m, σ (e (Fin.cast hlen.symm i)) = f (π i) := by
    intro i
    have h1 := List.getElem_of_eq (hl.trans h) (i := i.val)
      (by rw [List.length_ofFn, hlen]; exact i.isLt)
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply] at h1
    exact h1
  rw [key, key, hf.lt_iff_lt]

/-! ### Inversions of lists -/

-- The number of inversions of a list: pairs of entries, the larger one first.
def listInv : List ℕ → ℕ
  | [] => 0
  | x :: l => (l.filter fun y => decide (y < x)).length + listInv l

-- The number of pairs of an entry of `l₁` and a smaller entry of `l₂`.
def listCrossInv (l₁ l₂ : List ℕ) : ℕ :=
  (l₁.map fun x => (l₂.filter fun y => decide (y < x)).length).sum

theorem listInv_append (l₁ l₂ : List ℕ) :
    listInv (l₁ ++ l₂) = listInv l₁ + listInv l₂ + listCrossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInv, listCrossInv]
  | cons x l₁ ih =>
    simp only [List.cons_append, listInv, ih, listCrossInv, List.map_cons, List.sum_cons,
      List.filter_append, List.length_append]
    ring

theorem listCrossInv_le (l₁ l₂ : List ℕ) : listCrossInv l₁ l₂ ≤ l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [listCrossInv]
  | cons x l₁ ih =>
    simp only [listCrossInv, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := List.length_filter_le (fun y => decide (y < x)) l₂
    nlinarith

theorem listCrossInv_perm_left {l₁ l₁' : List ℕ} (h : l₁.Perm l₁') (l₂ : List ℕ) :
    listCrossInv l₁ l₂ = listCrossInv l₁' l₂ :=
  (h.map _).sum_eq

theorem listCrossInv_perm_right (l₁ : List ℕ) {l₂ l₂' : List ℕ} (h : l₂.Perm l₂') :
    listCrossInv l₁ l₂ = listCrossInv l₁ l₂' :=
  congrArg List.sum (List.map_congr_left fun _ _ => (h.filter _).length_eq)

theorem listInv_filter_add_le (l : List ℕ) (p : ℕ → Bool) :
    listInv (l.filter p) + listInv (l.filter fun x => !p x) ≤ listInv l := by
  induction l with
  | nil => simp [listInv]
  | cons x l ih =>
    have hsub : ∀ q : ℕ → Bool, ((l.filter q).filter fun y => decide (y < x)).length ≤
        (l.filter fun y => decide (y < x)).length := by
      intro q
      calc ((l.filter q).filter fun y => decide (y < x)).length
          = ((l.filter fun y => decide (y < x)).filter q).length := by
            rw [List.filter_filter, List.filter_filter]
            congr 1
            exact List.filter_congr fun y _ => Bool.and_comm _ _
        _ ≤ _ := List.length_filter_le _ _
    have h1 := hsub p
    have h2 := hsub fun y => !p y
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        listInv]
      omega
    · simp only [List.filter_cons, hp, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        listInv]
      omega

theorem listInv_eq_zero_of_pairwise {l : List ℕ} (h : l.Pairwise (· < ·)) : listInv l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [listInv, ih h.2, add_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_lt]
    exact fun y hy => (h.1 y hy).le

theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun j => p (f j) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ', ← ih]
    split_ifs <;> simp_all [add_comm]

-- The inversions of the one-line notation of a map are its pairs `i < j` with `f j < f i`.
theorem listInv_ofFn {n : ℕ} (f : Fin n → ℕ) :
    listInv (List.ofFn f) =
      (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ f q.2 < f q.1).card := by
  induction n with
  | zero => simp [listInv]
  | succ n ih =>
    rw [List.ofFn_succ, listInv, ih, length_filter_ofFn]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.succ_pos,
      Fin.not_lt_zero, false_and, true_and, ite_false, zero_add,
      Fin.succ_lt_succ_iff, decide_eq_true_eq]

-- On one-line notations, `listInv` counts the inversions of the permutation.
theorem listInv_map_val_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    listInv ((List.ofFn σ).map Fin.val) = permInversionCount σ := by
  rw [List.map_ofFn, listInv_ofFn, permInversionCount, permInversions]
  congr 1

/-! ### Descents of the complement -/

-- A permutation and its complement have `n - 1` descents together.
theorem permDescents_add_permDescents_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permDescents σ + permDescents ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) = n - 1 := by
  unfold permDescents
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i) ∪
        (Finset.univ.filter fun i : Fin n =>
          ∃ h : i.val + 1 < n, ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) ⟨i.val + 1, h⟩ <
            ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i) =
        Finset.univ.filter fun i : Fin n => (i : ℕ) < n - 1 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
      · intro hi
        have h : i.val + 1 < n := by omega
        have hne : σ ⟨i.val + 1, h⟩ ≠ σ i := fun e => by
          have := congrArg Fin.val (σ.injective e)
          simp at this
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
    rw [this, Fin.card_filter_val_lt]
    omega
  · rw [Finset.disjoint_filter]
    rintro i - ⟨h, h₁⟩ ⟨h', h₂⟩
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h₂
    exact lt_asymm h₁ h₂

end MetaMathlibExt
