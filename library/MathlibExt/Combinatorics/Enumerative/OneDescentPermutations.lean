/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PermutationOneLineNotation
import Mathlib.Tactic.IntervalCases

/-!
# Permutations with at most one descent

A permutation of `Fin N` with at most one descent lists the elements of a subset in increasing
order, then the others in increasing order (`exists_keep_of_permDescents_le_one`); for the subset
`{x | keep x}` this is the one-line notation of `splitPerm N keep`. This file also proves that every
minimal permutation with two descents contains `321`, `3142` or `2143`, so that every permutation
with at least two descents contains one of them (`hasPattern_of_two_le_permDescents`), and that
`2 ^ (K - 1)` permutations of `Fin (K + 1)` have one descent and neither start with `0` nor end with
`K` (`card_oneDescent_ends_moved`), following M. Bouvel and D. Rossin, Theoretical Computer Science
410 (2009), 847–858 (arXiv:0801.2524), Section 2.2.
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

/-! ### Two descents -/

-- The patterns `321`, `3142` and `2143`, with values from `0`.
def perm321 : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

/-- **The pattern $3142$.** The permutation $3142$ of $\{1, 2, 3, 4\}$, here with values from
$0$: the permutation of $\{0, 1, 2, 3\}$ with one-line notation $2\,0\,3\,1$.

Source: as defined on the repository page `descent-minimal-iff.md` in the folder
`minimal-permutations-with-given-descents/` of
`graph/roadmap/Combinatorics/permutations/permutation-statistics/`, which credits [Stefano Bilotta,
Elisabetta Grazzini, and Elisa Pergola, *Enumeration of Two Particular Sets of Minimal
Permutations*][bilotta2015enumeration] (Theorem 11) (not read; unverified). -/
def perm3142 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

/-- **The pattern $2143$.** The permutation $2143$ of $\{1, 2, 3, 4\}$, here with values from
$0$: the permutation of $\{0, 1, 2, 3\}$ with one-line notation $1\,0\,3\,2$.

Source: as defined on the repository page `descent-minimal-iff.md` in the folder
`minimal-permutations-with-given-descents/` of
`graph/roadmap/Combinatorics/permutations/permutation-statistics/`, which credits [Stefano Bilotta,
Elisabetta Grazzini, and Elisa Pergola, *Enumeration of Two Particular Sets of Minimal
Permutations*][bilotta2015enumeration] (Theorem 11) (not read; unverified). -/
def perm2143 : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

theorem permDescents_perm321 : permDescents perm321 = 2 := by decide

theorem permDescents_perm3142 : permDescents perm3142 = 2 := by decide

theorem permDescents_perm2143 : permDescents perm2143 = 2 := by decide

-- Every minimal permutation with two descents contains `321`, `3142` or `2143`.
theorem hasPattern_of_isMinimalWithDescents_two {m : ℕ} {β : Equiv.Perm (Fin m)}
    (hβ : IsMinimalWithDescents 2 β) :
    HasPattern β perm321 ∨ HasPattern β perm3142 ∨ HasPattern β perm2143 := by
  have hb := hβ.bounds (by norm_num)
  rw [isMinimalWithDescents_iff_eraseIdx] at hβ
  obtain ⟨h1, h2⟩ := hb
  interval_cases m
  · revert β
    decide +kernel
  · revert β
    decide +kernel

-- A permutation with at least two descents contains `321`, `3142` or `2143`.
theorem hasPattern_of_two_le_permDescents {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 2 ≤ permDescents σ) :
    HasPattern σ perm321 ∨ HasPattern σ perm3142 ∨ HasPattern σ perm2143 := by
  obtain ⟨m, β, hβ, hσβ⟩ := exists_isMinimalWithDescents_hasPattern (d := 2) (by norm_num) σ h
  rcases hasPattern_of_isMinimalWithDescents_two hβ with h' | h' | h'
  · exact Or.inl (hasPattern_trans hσβ h')
  · exact Or.inr (Or.inl (hasPattern_trans hσβ h'))
  · exact Or.inr (Or.inr (hasPattern_trans hσβ h'))

namespace MinimalDescentPermutations

/-! ### Splits -/

-- The elements `x` of `Fin N` with `keep x`, in increasing order, then the others, in increasing
-- order.
def splitList (N : ℕ) (keep : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter keep ++ (List.finRange N).filter fun x => !keep x

-- The permutation whose one-line notation is `splitList N keep`.
def splitPerm (N : ℕ) (keep : Fin N → Bool) : Equiv.Perm (Fin N) :=
  permOfList (splitList N keep) (List.filter_append_perm _ _)

theorem ofFn_splitPerm {N : ℕ} (keep : Fin N → Bool) :
    List.ofFn (splitPerm N keep) = splitList N keep :=
  ofFn_permOfList _ _

/-- The value of `splitPerm N keep` at `i : Fin N` is the entry of `splitList N keep` at
position `i`. -/
private theorem splitPerm_apply_eq_getElem {N : ℕ} (keep : Fin N → Bool) (i : Fin N) :
    splitPerm N keep i =
      (splitList N keep)[i.val]'(by rw [← ofFn_splitPerm, List.length_ofFn]; exact i.isLt) := by
  have := List.getElem_ofFn (f := splitPerm N keep) (i := i.val) (by simp)
  simp only [ofFn_splitPerm] at this
  exact this.symm

-- A split that puts `0` in the second part and the largest element in the first part has one
-- descent, and neither starts with `0` nor ends with the largest element.
theorem splitPerm_oneDescent_ends_moved {K : ℕ} {keep : Fin (K + 1) → Bool}
    (h0 : keep 0 = false) (hl : keep (Fin.last K) = true) :
    permDescents (splitPerm (K + 1) keep) = 1 ∧ splitPerm (K + 1) keep 0 ≠ 0 ∧
      splitPerm (K + 1) keep (Fin.last K) ≠ Fin.last K := by
  set F := (List.finRange (K + 1)).filter keep with hFdef
  set G := (List.finRange (K + 1)).filter (fun x => !keep x) with hGdef
  have hofFn : List.ofFn (splitPerm (K + 1) keep) = F ++ G := ofFn_splitPerm keep
  have hlen : F.length + G.length = K + 1 := by
    rw [← List.length_append, ← hofFn, List.length_ofFn]
  have hF : Fin.last K ∈ F := List.mem_filter.2 ⟨List.mem_finRange _, hl⟩
  have hG : (0 : Fin (K + 1)) ∈ G := List.mem_filter.2 ⟨List.mem_finRange _, by simp [h0]⟩
  have hFpos : 0 < F.length := List.length_pos_of_mem hF
  have hGpos : 0 < G.length := List.length_pos_of_mem hG
  have hF0 : splitPerm (K + 1) keep 0 = F[0] :=
    (splitPerm_apply_eq_getElem keep 0).trans (List.getElem_append_left (bs := G) hFpos)
  have hfirst : splitPerm (K + 1) keep 0 ≠ 0 := by
    intro h
    have hm : keep F[0] = true := (List.mem_filter.1 (List.getElem_mem hFpos)).2
    rw [← hF0, h, h0] at hm
    exact Bool.false_ne_true hm
  have hlast : splitPerm (K + 1) keep (Fin.last K) ≠ Fin.last K := by
    intro h
    have hK : splitPerm (K + 1) keep (Fin.last K) = G[K - F.length]'(by omega) :=
      (splitPerm_apply_eq_getElem keep (Fin.last K)).trans
        (List.getElem_append_right (as := F) (bs := G) (by simp; omega))
    have hm : (!keep G[K - F.length]) = true :=
      (List.mem_filter.1 (List.getElem_mem (l := G) (by omega))).2
    rw [← hK, h, hl] at hm
    exact absurd hm (by decide)
  refine ⟨?_, hfirst, hlast⟩
  rw [permDescents_eq_listDescents, hofFn, listDescents_append, listDescents_filter_finRange,
    listDescents_filter_finRange]
  have hle := descentIndicator_le_one F.getLast? G.head?
  have hne : descentIndicator F.getLast? G.head? ≠ 0 := by
    intro h0'
    have hz : listDescents (F ++ G) = 0 := by
      rw [listDescents_append, listDescents_filter_finRange, listDescents_filter_finRange, h0']
    have heq := eq_finRange_of_isChain (List.filter_append_perm _ _)
      ((listDescents_eq_zero_iff _).1 hz)
    apply hfirst
    rw [hF0, List.getElem_append_left' hFpos G]
    exact (List.getElem_of_eq heq _).trans (by simp)
  omega

-- A permutation with at most one descent lists the elements of a subset in increasing order, then
-- the others in increasing order.
theorem exists_keep_of_permDescents_le_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : permDescents σ ≤ 1) : ∃ keep : Fin n → Bool, List.ofFn σ = splitList n keep := by
  classical
  have hp : (List.ofFn σ).Perm (List.finRange n) := ofFn_perm_finRange σ
  have hnd : (List.ofFn σ).Nodup := List.nodup_ofFn.2 σ.injective
  -- two increasing parts give the split
  have key : ∀ u v : List (Fin n), List.ofFn σ = u ++ v → u.IsChain (· < ·) →
      v.IsChain (· < ·) → ∃ keep : Fin n → Bool, List.ofFn σ = splitList n keep := by
    intro u v huv hu hv
    have hnd' : (u ++ v).Nodup := huv ▸ hnd
    have hmem : ∀ x, x ∈ u ∨ x ∈ v := fun x =>
      List.mem_append.1 (huv ▸ hp.mem_iff.2 (List.mem_finRange x))
    have hdis : ∀ x ∈ u, x ∉ v := fun x hxu hxv => (List.nodup_append.1 hnd').2.2 x hxu x hxv rfl
    refine ⟨fun x => decide (x ∈ u), ?_⟩
    have e1 : (List.finRange n).filter (fun x => decide (x ∈ u)) = u :=
      ((List.pairwise_lt_finRange n).filter _).eq_of_mem_iff (List.isChain_iff_pairwise.1 hu)
        fun x => by simp
    have e2 : (List.finRange n).filter (fun x => !decide (x ∈ u)) = v := by
      refine ((List.pairwise_lt_finRange n).filter _).eq_of_mem_iff
        (List.isChain_iff_pairwise.1 hv) fun x => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun hx => (hmem x).resolve_left hx, fun hx hxu => hdis x hxu hx⟩
    rw [huv, splitList, e1, e2]
  -- the maximal increasing substrings of the one-line notation
  have hflat := List.flatten_splitBy (fun a b : Fin n => decide (a < b)) (List.ofFn σ)
  have hch : ∀ g ∈ (List.ofFn σ).splitBy (fun a b : Fin n => decide (a < b)),
      g.IsChain (· < ·) :=
    fun g hg => (List.isChain_of_mem_splitBy hg).imp fun a b h => by simpa using h
  have hlen : ((List.ofFn σ).splitBy (fun a b : Fin n => decide (a < b))).length ≤ 2 := by
    by_cases hne : List.ofFn σ = []
    · rw [hne]
      simp
    · rw [length_splitBy_lt _ hnd hne, ← permDescents_eq_listDescents]
      omega
  generalize (List.ofFn σ).splitBy (fun a b : Fin n => decide (a < b)) = G at hflat hch hlen
  match G, hflat, hch, hlen with
  | [], hflat, _, _ => exact key [] [] (by simpa using hflat.symm) (by simp) (by simp)
  | [u], hflat, hch, _ => exact key u [] (by simpa using hflat.symm) (hch u (by simp)) (by simp)
  | [u, v], hflat, hch, _ =>
    exact key u v (by simpa using hflat.symm) (hch u (by simp)) (hch v (by simp))
  | _ :: _ :: _ :: _, _, _, hlen => simp at hlen

/-! ### The permutations with one descent whose first and last entries move -/

-- In a split that puts `0` in the second part, the elements before `0` are those of the first
-- part.
theorem splitPerm_symm_lt_symm_zero_iff {K : ℕ} {keep : Fin (K + 1) → Bool} (h0 : keep 0 = false)
    (x : Fin (K + 1)) :
    (splitPerm (K + 1) keep).symm x < (splitPerm (K + 1) keep).symm 0 ↔ keep x = true := by
  set δ := splitPerm (K + 1) keep
  set F := (List.finRange (K + 1)).filter keep
  set G := (List.finRange (K + 1)).filter (fun x => !keep x)
  have hofFn : List.ofFn δ = F ++ G := ofFn_splitPerm keep
  have hlen : F.length + G.length = K + 1 := by
    rw [← List.length_append, ← hofFn, List.length_ofFn]
  have hG0 : G = 0 :: (List.map Fin.succ (List.finRange K)).filter (fun x => !keep x) := by
    simp only [G, List.finRange_succ, List.filter_cons, h0, Bool.not_false, ite_true]
  have hpos0 : (δ.symm 0 : ℕ) = F.length := by
    have hlt : F.length < K + 1 := by
      have : 0 < G.length := by rw [hG0]; simp
      omega
    have h1 : δ ⟨F.length, hlt⟩ = 0 :=
      (splitPerm_apply_eq_getElem keep _).trans
        ((List.getElem_append_right (as := F) (bs := G) (le_refl _)).trans (by simp [hG0]))
    rw [← h1, Equiv.symm_apply_apply]
  rw [Fin.lt_def, hpos0]
  constructor
  · intro hx
    by_contra hk
    have hxG : x ∈ G := List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hk⟩
    obtain ⟨j, hj, hGj⟩ := List.mem_iff_getElem.1 hxG
    have h1 : δ ⟨F.length + j, by omega⟩ = x :=
      (splitPerm_apply_eq_getElem keep _).trans
        ((List.getElem_append_right (as := F) (bs := G) (by simp)).trans (by simpa using hGj))
    rw [← h1, Equiv.symm_apply_apply] at hx
    simp at hx
  · intro hk
    have hxF : x ∈ F := List.mem_filter.2 ⟨List.mem_finRange _, hk⟩
    obtain ⟨j, hj, hFj⟩ := List.mem_iff_getElem.1 hxF
    have h1 : δ ⟨j, by omega⟩ = x :=
      (splitPerm_apply_eq_getElem keep _).trans ((List.getElem_append_left (bs := G) hj).trans hFj)
    rw [← h1, Equiv.symm_apply_apply]
    exact hj

-- A permutation of `Fin (K + 1)` with one descent that neither starts with `0` nor ends with `K` is
-- a split that puts `0` in the second part and `K` in the first.
theorem exists_keep_of_oneDescent_ends_moved {K : ℕ} {δ : Equiv.Perm (Fin (K + 1))}
    (hd : permDescents δ = 1) (h0 : δ 0 ≠ 0) (hl : δ (Fin.last K) ≠ Fin.last K) :
    ∃ keep : Fin (K + 1) → Bool, keep 0 = false ∧ keep (Fin.last K) = true ∧
      δ = splitPerm (K + 1) keep := by
  obtain ⟨keep, hk⟩ := exists_keep_of_permDescents_le_one (σ := δ) (by omega)
  have hδ : δ = splitPerm (K + 1) keep :=
    Equiv.ext (congrFun (List.ofFn_injective (hk.trans (ofFn_splitPerm keep).symm)))
  refine ⟨keep, ?_, ?_, hδ⟩
  · by_contra hk0
    simp only [Bool.not_eq_false] at hk0
    apply h0
    have hhead : (List.ofFn δ).head? = some (δ 0) := by simp [List.ofFn_succ]
    rw [hk, splitList, List.finRange_succ, List.filter_cons, hk0] at hhead
    simpa using hhead.symm
  · by_contra hkK
    simp only [Bool.not_eq_true] at hkK
    apply hl
    have hlast : (List.ofFn δ).getLast? = some (δ (Fin.last K)) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_append]
      simp
    rw [hk, splitList, List.getLast?_append, List.finRange_succ_last, List.filter_append] at hlast
    simp [hkK] at hlast
    exact hlast.symm

theorem card_filter_not_mem_zero_mem_last {K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ.filter fun S : Finset (Fin (K + 1)) => 0 ∉ S ∧ Fin.last K ∈ S).card =
      2 ^ (K - 1) := by
  have hne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  set M := (Finset.univ.erase (0 : Fin (K + 1))).erase (Fin.last K)
  have hM : M.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hM, ← Finset.card_powerset]
  refine Finset.card_bij' (fun S _ => S.erase (Fin.last K)) (fun T _ => insert (Fin.last K) T)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine Finset.mem_powerset.2 fun x hx => ?_
    obtain ⟨hxl, hxS⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2 ⟨hxl, Finset.mem_erase.2 ⟨fun h => hS.1 (h ▸ hxS), Finset.mem_univ _⟩⟩
  · intro T hT
    have hT' := Finset.mem_powerset.1 hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
      and_true]
    rintro (h | h)
    · exact hne h
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hT' h)).2).1 rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS.2
  · intro T hT
    have hT' := Finset.mem_powerset.1 hT
    exact Finset.erase_insert fun h => (Finset.mem_erase.1 (hT' h)).1 rfl

end MinimalDescentPermutations

open MinimalDescentPermutations

-- There are `2 ^ (K - 1)` permutations of `Fin (K + 1)` with one descent that neither start with
-- `0` nor end with `K`.
theorem card_oneDescent_ends_moved {K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ.filter fun δ : Equiv.Perm (Fin (K + 1)) =>
      permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last K) ≠ Fin.last K).card = 2 ^ (K - 1) := by
  classical
  rw [← card_filter_not_mem_zero_mem_last hK]
  refine Finset.card_bij' (fun δ _ => Finset.univ.filter fun x => δ.symm x < δ.symm 0)
    (fun S _ => splitPerm (K + 1) fun x => decide (x ∈ S)) ?_ ?_ ?_ ?_
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
    obtain ⟨keep, hk0, hkK, rfl⟩ := exists_keep_of_oneDescent_ends_moved hδ.1 hδ.2.1 hδ.2.2
    exact ⟨lt_irrefl _, (splitPerm_symm_lt_symm_zero_iff hk0 _).2 hkK⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact splitPerm_oneDescent_ends_moved (by simpa using hS.1) (by simpa using hS.2)
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
    obtain ⟨keep, hk0, hkK, rfl⟩ := exists_keep_of_oneDescent_ends_moved hδ.1 hδ.2.1 hδ.2.2
    congr 1
    funext x
    simp [splitPerm_symm_lt_symm_zero_iff hk0]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    ext x
    simp [splitPerm_symm_lt_symm_zero_iff (keep := fun x => decide (x ∈ S)) (by simpa using hS.1)]

end MetaMathlibExt
