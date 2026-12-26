/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricSplit

@[expose] public section

/-! # A block interchange as two transpositions of the anchored cyclic successor

Exchanging the blocks `[i,j)` and `[k,l)` of a row, `i < j ≤ k < l`, permutes its positions by
`blockPerm`. In the anchored cyclic successor of the row, this changes exactly the outgoing
edges of the anchored positions `i, j, k, l`:
`successor (blockPerm …) = finRotate (n+1) * swap i k * swap j l`. When `j = k` the two
transpositions share a point and form the three-cycle of a transposition.
-/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

/- The old position of position `t` after exchanging the blocks `[i,j)` and `[k,l)`. -/
def blockSource (i j k l t : ℕ) : ℕ :=
  if t < i then t
  else if t + k < i + l then t + k - i
  else if t + j < i + l then t + k + j - i - l
  else if t < l then t + j - l
  else t

/- The new position of the old position `s` after exchanging `[i,j)` and `[k,l)`. -/
def blockTarget (i j k l s : ℕ) : ℕ :=
  if s < i then s
  else if s < j then s + l - j
  else if s < k then s + i + l - k - j
  else if s < l then s + i - k
  else s

section Positions

variable {i j k l : ℕ}

lemma blockSource_lt {n t : ℕ} (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n) (ht : t < n) :
    blockSource i j k l t < n := by
  unfold blockSource
  split_ifs <;> omega

lemma blockTarget_lt {n s : ℕ} (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n) (hs : s < n) :
    blockTarget i j k l s < n := by
  unfold blockTarget
  split_ifs <;> omega

lemma blockTarget_blockSource (h : i ≤ j ∧ j ≤ k ∧ k ≤ l) (t : ℕ) :
    blockTarget i j k l (blockSource i j k l t) = t := by
  unfold blockSource blockTarget
  split_ifs <;> omega

lemma blockSource_blockTarget (h : i ≤ j ∧ j ≤ k ∧ k ≤ l) (s : ℕ) :
    blockSource i j k l (blockTarget i j k l s) = s := by
  unfold blockSource blockTarget
  split_ifs <;> omega

end Positions

/- The positions of a row after exchanging its blocks `[i,j)` and `[k,l)`: position `t` of the
new row holds the letter at position `blockPerm … t` of the old row. -/
def blockPerm (n i j k l : ℕ) (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n) : Perm (Fin n) where
  toFun t := ⟨blockSource i j k l t, blockSource_lt h t.isLt⟩
  invFun s := ⟨blockTarget i j k l s, blockTarget_lt h s.isLt⟩
  left_inv t := Fin.ext (blockTarget_blockSource ⟨h.1, h.2.1, h.2.2.1⟩ t)
  right_inv s := Fin.ext (blockSource_blockTarget ⟨h.1, h.2.1, h.2.2.1⟩ s)

@[simp] lemma blockPerm_val {n i j k l : ℕ} (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n) (t : Fin n) :
    (blockPerm n i j k l h t).val = blockSource i j k l t.val := rfl

/- The exchanged word, as `neighbors` writes it, read through the old positions. -/
lemma getElem?_exchange {α : Type*} (x : List α) {i j k l : ℕ}
    (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ x.length) (t : ℕ) :
    (x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
        (x.drop i).take (j - i) ++ x.drop l)[t]? =
      if t < x.length then x[blockSource i j k l t]? else none := by
  simp only [List.getElem?_append, List.getElem?_take, List.getElem?_drop, List.length_append,
    List.length_take, List.length_drop]
  unfold blockSource
  split_ifs <;> first
    | rfl
    | (congr 1; omega)
    | (rw [List.getElem?_eq_none (by omega)])

/- A block interchange of a permutation row is the row of the permuted positions. -/
lemma exchange_permWord {n i j k l : ℕ} (p : Perm (Fin n)) (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n) :
    (permWord p).take i ++ ((permWord p).drop k).take (l - k) ++
        ((permWord p).drop j).take (k - j) ++ ((permWord p).drop i).take (j - i) ++
        (permWord p).drop l = permWord (p * blockPerm n i j k l h) := by
  apply List.ext_getElem?
  intro t
  rw [getElem?_exchange _ (by rwa [length_permWord]), length_permWord]
  split_ifs with ht
  · have hs := blockSource_lt h ht
    simp only [permWord, List.getElem?_ofFn, dite_eq_left ht, dite_eq_left hs, Perm.mul_apply]
    rfl
  · exact (List.getElem?_eq_none (by rw [length_permWord]; omega)).symm

/- The old anchored position of anchored position `t`; the anchor `0` stays in place. -/
def anchoredSource (i j k l t : ℕ) : ℕ := if t = 0 then 0 else blockSource i j k l (t - 1) + 1

/- A transposition of naturals. -/
def natSwap (a b x : ℕ) : ℕ := if x = a then b else if x = b then a else x

/- The cyclic successor of `0, 1, …, n`. -/
def natNext (n t : ℕ) : ℕ := if t = n then 0 else t + 1

private lemma blockSource_cases {i j k l : ℕ} (h : i < j ∧ j ≤ k ∧ k < l) (t : ℕ) :
    (t < i ∧ blockSource i j k l t = t) ∨
    (i ≤ t ∧ t + k < i + l ∧ blockSource i j k l t + i = t + k) ∨
    (i + l ≤ t + k ∧ t + j < i + l ∧ blockSource i j k l t + i + l = t + k + j) ∨
    (i + l ≤ t + j ∧ t < l ∧ blockSource i j k l t + l = t + j) ∨
    (l ≤ t ∧ blockSource i j k l t = t) := by
  unfold blockSource
  split_ifs <;> omega

private lemma natNext_natSwap_cases (n i j k l a : ℕ) (h : i < j ∧ j ≤ k ∧ k < l ∧ l ≤ n) :
    (a = j ∧ l = n ∧ natNext n (natSwap i k (natSwap j l a)) = 0) ∨
    (a = j ∧ l ≠ n ∧ natNext n (natSwap i k (natSwap j l a)) = l + 1) ∨
    (a = l ∧ j = k ∧ natNext n (natSwap i k (natSwap j l a)) = i + 1) ∨
    (a = l ∧ j ≠ k ∧ natNext n (natSwap i k (natSwap j l a)) = j + 1) ∨
    (a = i ∧ natNext n (natSwap i k (natSwap j l a)) = k + 1) ∨
    (a = k ∧ a ≠ j ∧ natNext n (natSwap i k (natSwap j l a)) = i + 1) ∨
    (a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ a = n ∧ natNext n (natSwap i k (natSwap j l a)) = 0) ∨
    (a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ a ≠ n ∧
      natNext n (natSwap i k (natSwap j l a)) = a + 1) := by
  have hji : j ≠ i := by omega
  have hki : k ≠ i := by omega
  have hli : l ≠ i := by omega
  have hlj : l ≠ j := by omega
  have hlk : l ≠ k := by omega
  have hin : i ≠ n := by omega
  have hjn : j ≠ n := by omega
  have hkn : k ≠ n := by omega
  by_cases haj : a = j
  · subst a
    have hswap : natSwap i k (natSwap j l j) = l := by simp [natSwap, hli, hlk]
    rw [hswap]
    by_cases hln : l = n <;> simp [natNext, hln]
  · by_cases hal : a = l
    · subst a
      by_cases hjk : j = k
      · subst k
        simp [natNext, natSwap, hlj, hji, hin]
      · simp [natNext, natSwap, hlj, hji, hjk, hjn]
    · by_cases hai : a = i
      · subst a
        simp [natNext, natSwap, haj, hal, hkn]
      · by_cases hak : a = k
        · subst a
          simp [natNext, natSwap, haj, hal, hai, hin]
        · have hswap : natSwap i k (natSwap j l a) = a := by
            simp [natSwap, hai, haj, hak, hal]
          rw [hswap]
          by_cases han : a = n
          · subst a
            simp [natNext, hai, haj, hak, hal]
          · simp [natNext, hai, haj, hak, hal, han]

private lemma blockSource_zero_step {n i j k l : ℕ} (h : i < j ∧ j ≤ k ∧ k < l ∧ l ≤ n) :
    blockSource i j k l 0 + 1 = natNext n (natSwap i k (natSwap j l 0)) := by
  unfold blockSource natNext natSwap
  split_ifs <;> omega

private lemma blockSource_succ_step {n i j k l s : ℕ} (h : i < j ∧ j ≤ k ∧ k < l ∧ l ≤ n)
    (hs : s < n) :
    (if s + 1 = n then 0 else blockSource i j k l (s + 1) + 1) =
      natNext n (natSwap i k (natSwap j l (blockSource i j k l s + 1))) := by
  have h₁ := blockSource_cases ⟨h.1, h.2.1, h.2.2.1⟩ s
  have h₂ := blockSource_cases ⟨h.1, h.2.1, h.2.2.1⟩ (s + 1)
  have hX := natNext_natSwap_cases n i j k l (blockSource i j k l s + 1) h
  generalize blockSource i j k l (s + 1) = b₂ at h₂ ⊢
  generalize natNext n (natSwap i k (natSwap j l (blockSource i j k l s + 1))) = X at hX ⊢
  generalize blockSource i j k l s = b₁ at h₁ hX
  split_ifs <;>
  rcases h₁ with h₁ | h₁ | h₁ | h₁ | h₁ <;>
  rcases h₂ with h₂ | h₂ | h₂ | h₂ | h₂ <;>
  rcases hX with hX | hX | hX | hX | hX | hX | hX | hX <;>
  omega

/- The cyclic successor after the exchange, in old anchored positions. -/
lemma anchoredSource_natNext {n i j k l t : ℕ} (h : i < j ∧ j ≤ k ∧ k < l ∧ l ≤ n) (ht : t ≤ n) :
    anchoredSource i j k l (natNext n t) =
      natNext n (natSwap i k (natSwap j l (anchoredSource i j k l t))) := by
  rcases t with _ | s
  · have hn : natNext n 0 = 1 := by
      unfold natNext
      split_ifs <;> omega
    rw [hn]
    exact blockSource_zero_step h
  · have hL : anchoredSource i j k l (natNext n (s + 1)) =
        if s + 1 = n then 0 else blockSource i j k l (s + 1) + 1 := by
      unfold natNext
      split_ifs <;> rfl
    rw [hL]
    exact blockSource_succ_step h (by omega)

lemma anchored_val {n : ℕ} (p : Perm (Fin n)) (x : Fin (n + 1)) :
    (anchored p x).val = if h : x.val = 0 then 0 else (p ⟨x.val - 1, by omega⟩).val + 1 := by
  refine Fin.cases ?_ (fun t => ?_) x
  · simp
  · simp [anchored_succ]

lemma anchored_blockPerm_val {n i j k l : ℕ} (h : i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ n)
    (x : Fin (n + 1)) :
    (anchored (blockPerm n i j k l h) x).val = anchoredSource i j k l x.val := by
  rw [anchored_val, anchoredSource]
  split_ifs <;> rfl

lemma swap_val {m : ℕ} (a b x : Fin m) : (swap a b x).val = natSwap a.val b.val x.val := by
  rw [swap_apply_def, natSwap]
  by_cases h₁ : x = a
  · subst h₁
    simp
  · have h₁' : x.val ≠ a.val := fun e => h₁ (Fin.ext e)
    by_cases h₂ : x = b
    · subst h₂
      simp [h₁, h₁']
    · have h₂' : x.val ≠ b.val := fun e => h₂ (Fin.ext e)
      simp [h₁, h₁', h₂, h₂']

lemma finRotate_val {n : ℕ} (x : Fin (n + 1)) : (finRotate (n + 1) x).val = natNext n x.val := by
  rw [coe_finRotate, natNext]
  simp only [Fin.ext_iff, Fin.val_last]

/- The anchored cyclic successor of a block interchange of positions: only the outgoing edges
of the anchored positions `i, j, k, l` change. -/
lemma successor_blockPerm {n i j k l : ℕ} (h : i < j ∧ j ≤ k ∧ k < l ∧ l ≤ n) :
    successor (blockPerm n i j k l ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩) =
      finRotate (n + 1) * swap ⟨i, by omega⟩ ⟨k, by omega⟩ * swap ⟨j, by omega⟩ ⟨l, by omega⟩ := by
  apply Equiv.ext
  intro x
  obtain ⟨t, rfl⟩ :=
    (anchored (blockPerm n i j k l ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩)).surjective x
  rw [successor, permCongr_apply, symm_apply_apply]
  apply Fin.ext
  rw [Perm.mul_apply, Perm.mul_apply, anchored_blockPerm_val, finRotate_val, finRotate_val,
    swap_val, swap_val, anchored_blockPerm_val]
  exact anchoredSource_natNext h (Nat.lt_succ_iff.mp t.isLt)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
