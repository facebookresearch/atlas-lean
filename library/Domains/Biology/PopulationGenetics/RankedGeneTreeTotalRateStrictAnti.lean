/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree

/-!
# Strict decrease of total coalescence rates

A feasible merger decreases the total rate, and the decrease extends to any feasible
finite stretch of a ranked gene history.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), the distinct-rates condition used in Theorem 3 (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent Finset

variable {n : ℕ}

private def blockRate {n : ℕ} (P bs : List (Finset (Fin n))) : ℕ :=
  (P.map fun z => ((bs.filter fun B => B ⊆ z).length).choose 2).sum

private def blocksFit {n : ℕ} (P bs : List (Finset (Fin n))) : Prop :=
  ∀ B ∈ bs, ∃ z ∈ P, B ⊆ z

private theorem merger_rates {n : ℕ} (P bs : List (Finset (Fin n))) (a b : ℕ)
    (hab : a < b) (hb : b < bs.length)
    (hf : blocksFit P (mergeBlocks bs a b)) :
    blocksFit P bs ∧ blockRate P (mergeBlocks bs a b) < blockRate P bs := by
  have ha : a < bs.length := hab.trans hb
  have hae : a < (bs.eraseIdx b).length := by
    rw [List.length_eraseIdx_of_lt hb]
    omega
  let X := bs[a]
  let Y := bs[b]
  let R := (bs.eraseIdx b).eraseIdx a
  have ea : (bs.eraseIdx b)[a] = X := by
    simp [List.getElem_eraseIdx, hab, X]
  have old : bs.Perm (Y :: X :: R) := by
    exact (List.getElem_cons_eraseIdx_perm hb).symm.trans
      (List.Perm.cons Y (by simpa [ea, R] using
        (List.getElem_cons_eraseIdx_perm hae).symm))
  have new : (mergeBlocks bs a b).Perm ((X ∪ Y) :: R) := by
    simpa [mergeBlocks, List.eraseIdx_set_gt hab, X, Y,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, R] using
      (List.set_perm_cons_eraseIdx hae (X ∪ Y))
  obtain ⟨z, hz, hxy⟩ := hf (X ∪ Y) (new.symm.subset (by simp))
  have fitsR : blocksFit P R := fun B hB => hf B (new.symm.subset (by simp [hB]))
  refine ⟨?_, ?_⟩
  · intro B hB
    rcases List.mem_cons.mp (old.subset hB) with rfl | hB
    · exact ⟨z, hz, subset_union_right.trans hxy⟩
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨z, hz, subset_union_left.trans hxy⟩
    exact fitsR B hB
  · have counts (w : Finset (Fin n)) :
        ((mergeBlocks bs a b).filter fun B => B ⊆ w).length =
          (((X ∪ Y) :: R).filter fun B => B ⊆ w).length ∧
        (bs.filter fun B => B ⊆ w).length =
          ((Y :: X :: R).filter fun B => B ⊆ w).length :=
      ⟨(new.filter _).length_eq, (old.filter _).length_eq⟩
    have leRate (w : Finset (Fin n)) :
        (((mergeBlocks bs a b).filter fun B => B ⊆ w).length).choose 2 ≤
          ((bs.filter fun B => B ⊆ w).length).choose 2 := by
      rw [(counts w).1, (counts w).2]
      apply Nat.choose_le_choose
      simp only [List.filter_cons]
      by_cases hx : X ⊆ w <;> by_cases hy : Y ⊆ w <;>
        simp [union_subset_iff, hx, hy]
    have ltRate :
        (((mergeBlocks bs a b).filter fun B => B ⊆ z).length).choose 2 <
          ((bs.filter fun B => B ⊆ z).length).choose 2 := by
      rw [(counts z).1, (counts z).2]
      simp only [List.filter_cons, decide_eq_true hxy, ite_true,
        decide_eq_true (subset_union_left.trans hxy),
        decide_eq_true (subset_union_right.trans hxy), List.length_cons]
      rw [Nat.choose_succ_succ' ((R.filter fun B => B ⊆ z).length + 1) 1]
      simp only [Nat.choose_one_right, Nat.reduceAdd]
      omega
    exact List.sum_lt_sum (fun w => (((mergeBlocks bs a b).filter fun B => B ⊆ w).length).choose 2)
      (fun w => ((bs.filter fun B => B ⊆ w).length).choose 2) (fun w _ => leRate w)
      ⟨z, hz, ltRate⟩

private theorem mergeAlong_rates {n k : ℕ} (P bs : List (Finset (Fin n)))
    (G : RankedHistory k) (hlen : bs.length = k) (t : ℕ) (ht : t < k) :
    (mergeAlong bs G t).length = k - t ∧
      (blocksFit P (mergeAlong bs G t) → ∀ i j : ℕ, i < j → j ≤ t →
        blockRate P (mergeAlong bs G j) < blockRate P (mergeAlong bs G i)) := by
  induction t with
  | zero =>
    refine ⟨by simpa [mergeAlong] using hlen, ?_⟩
    intro _ i j hij hj
    omega
  | succ t ih =>
    have htk : t < k - 1 := by omega
    obtain ⟨hl, hr⟩ := ih (by omega)
    let s := (G ⟨t, htk⟩).1.map Fin.valEmbedding
    have hc : s.card = 2 := by simp [s, (G ⟨t, htk⟩).property]
    have hs : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' hs
    let b := s.max' hs
    have hab : a < b := s.min'_lt_max'_of_card (by omega)
    have hb : b < (mergeAlong bs G t).length := by
      obtain ⟨x, _, hx⟩ := mem_map.mp (s.max'_mem hs)
      rw [hl]
      change s.max' hs < k - t
      rw [← hx]
      exact x.isLt
    have step : mergeAlong bs G (t + 1) = mergeBlocks (mergeAlong bs G t) a b := by
      simp only [mergeAlong, List.take_succ_eq_append_getElem
        (show t < (List.finRange (k - 1)).length by simpa using htk),
        List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_finRange]
      change mergeBlocks _ (s.min.getD 0) (s.max.getD 0) = _
      rw [← coe_min' hs, ← coe_max' hs]
      rfl
    refine ⟨?_, ?_⟩
    · rw [step, mergeBlocks, List.length_eraseIdx_of_lt (by simpa using hb),
        List.length_set, hl]
      omega
    · intro hf
      obtain ⟨hf', hdrop⟩ := merger_rates P (mergeAlong bs G t) a b hab hb (step ▸ hf)
      have prev := hr hf'
      intro i j hij hj
      by_cases hjt : j ≤ t
      · exact prev i j hij hjt
      have ej : j = t + 1 := by omega
      subst j
      rw [step]
      by_cases eit : i = t
      · simpa [eit] using hdrop
      exact hdrop.trans (prev i t (by omega) le_rfl)

/-- In finite epoch $e<n-2$ let $P$ be its populations. If
$q+m<n$ and every block after $q+m$ prescribed mergers lies in a population of $P$, then
$r_j=\operatorname{totalRate}(P,G,q+j)$ strictly decreases for $0\le j\le m$: whenever
$j<k$ one has $r_k<r_j$. The last rate may be zero; when $m=0$ there is no pair to compare. -/
public theorem totalRate_strictAnti (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    StrictAnti fun j : Fin (m + 1) => totalRate (epoch S e).1 G (q + j.val)
    := by
  have hf' : blocksFit (epoch S e).1
      (mergeAlong ((List.finRange n).map fun x => {x}) G (q + m)) := by
    simpa [blocksFit, mergeAlong_singletons, fits, List.all_eq_true, List.any_eq_true] using hf
  have hr := (mergeAlong_rates (epoch S e).1 ((List.finRange n).map fun x => {x}) G
    (by simp) (q + m) h).2 hf'
  intro i j hij
  simpa [blockRate, totalRate, occupancy, mergeAlong_singletons] using
    hr (q + i.val) (q + j.val) (Nat.add_lt_add_left hij q) (by omega)

end Domains.Biology.PopulationGenetics.RankedGeneTree
