/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.TensorEmbedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import MathlibExt.Analysis.Series.CentralBinomPowerSum

/-!
# Equal ranks in two subsequences sharing one site

For a fixed union of size `2*k + 1`, count ordered pairs of `(k+1)`-subsets whose common
site has the same rank in both. These are the leading terms of the expected tensor distance.
-/

namespace Cslib.Bioinformatics.Sketching.TensorEmbedding

open Finset

variable {n k : ℕ}

private theorem rank_card {S : Finset (Fin n)} (h : #S = k) (i : Fin k) :
    #(S.filter (· < S.orderEmbOfFin h i)) = i.val := by
  let f := S.orderEmbOfFin h
  calc
    _ = #((univ.map f.toEmbedding).filter (· < f i)) := by rw [S.map_orderEmbOfFin_univ h]
    _ = #(Iio i) := by
      rw [filter_map, card_map]
      congr 1
      ext j
      simp
    _ = _ := Fin.card_Iio i

private theorem rank_iff {S : Finset (Fin n)} (h : #S = k) (i : Fin k) (x : Fin n) :
    S.orderEmbOfFin h i = x ↔ x ∈ S ∧ #(S.filter (· < x)) = i.val := by
  constructor
  · rintro rfl
    exact ⟨S.orderEmbOfFin_mem h i, rank_card h i⟩
  · rintro ⟨hx, he⟩
    obtain ⟨j, rfl⟩ := show x ∈ Set.range (S.orderEmbOfFin h) by rwa [S.range_orderEmbOfFin]
    rw [rank_card] at he
    rw [Fin.ext he]

private theorem split_card {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    #(S.filter (· < x)) + #(S.filter (x < ·)) + 1 = #S := by
  have d : Disjoint (S.filter (· < x)) (S.filter (x < ·)) := by
    simp only [disjoint_left, mem_filter]; grind
  have e : S.filter (· < x) ∪ S.filter (x < ·) = S.erase x := by
    ext y
    simp only [mem_union, mem_filter, mem_erase]; grind
  rw [← card_union_of_disjoint d, e, card_erase_add_one hx]

private theorem intersection {A B U : Finset (Fin n)} {x : Fin n}
    (ha : #A = k + 1) (hb : #B = k + 1) (hu : #U = 2 * k + 1) (e : A ∪ B = U)
    (xa : x ∈ A) (xb : x ∈ B) : A ∩ B = {x} := by
  have h := card_union_add_card_inter A B
  rw [e, hu, ha, hb] at h
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨xa, xb⟩))
    (by rw [card_singleton]; omega)).symm

private theorem lower_parts {A B U : Finset (Fin n)} {x : Fin n}
    (e : A ∪ B = U) (f : A ∩ B = {x}) :
    #(A.filter (· < x)) + #(B.filter (· < x)) = #(U.filter (· < x)) := by
  have d : Disjoint (A.filter (· < x)) (B.filter (· < x)) := by
    rw [disjoint_left]
    intro y ha hb
    have hy := mem_inter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1⟩
    rw [f, mem_singleton] at hy
    exact (mem_filter.mp ha).2.ne hy
  rw [← card_union_of_disjoint d, ← filter_union, e]

-- A shared site at rank i in both sets has rank 2i in their union. The first set
-- chooses half the sites on either side; the second takes the complements and the pivot.
private theorem rank_fiber {U : Finset (Fin n)} (hu : #U = 2 * k + 1) (i : Fin (k + 1)) :
    #{p : Positions n (k + 1) × Positions n (k + 1) |
      p.1.val ∪ p.2.val = U ∧ positions p.1 i = positions p.2 i} =
      i.val.centralBinom * (k - i.val).centralBinom := by
  let j : Fin (2 * k + 1) := ⟨2 * i.val, by omega⟩
  let x := U.orderEmbOfFin hu j
  have hx : x ∈ U := U.orderEmbOfFin_mem hu j
  have hL : #(U.filter (· < x)) = 2 * i.val := rank_card hu j
  have hR : #(U.filter (x < ·)) = 2 * (k - i.val) := by
    have := split_card hx
    omega
  have pivot (a b : Positions n (k + 1)) (e : a.val ∪ b.val = U)
      (he : positions a i = positions b i) :
      x ∈ a.val ∧ x ∈ b.val ∧ #(a.val.filter (· < x)) = i.val ∧ a.val ∩ b.val = {x} := by
    have ha := (mem_powersetCard.mp a.property).2
    have hb := (mem_powersetCard.mp b.property).2
    obtain ⟨xa, ra⟩ := (rank_iff ha i _).mp (show a.val.orderEmbOfFin ha i = positions a i from rfl)
    obtain ⟨xb, rb⟩ := (rank_iff hb i (positions a i)).mp he.symm
    have hI := intersection ha hb hu e xa xb
    have lo := lower_parts e hI
    have xt : x = positions a i := (rank_iff hu j _).mpr
      ⟨e ▸ mem_union_left _ xa, by change _ = 2 * i.val; omega⟩
    rw [xt]
    exact ⟨xa, xb, ra, hI⟩
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    ← hL, ← hR, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij (fun p _ => (p.1.val.filter (· < x), p.1.val.filter (x < ·))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨e, he⟩ := (mem_filter.mp hp).2
    obtain ⟨xa, _, ra, _⟩ := pivot a b e he
    have ha := (mem_powersetCard.mp a.property).2
    have sub : a.val ⊆ U := e ▸ subset_union_left
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset_filter _ sub, ra⟩,
      mem_powersetCard.mpr ⟨filter_subset_filter _ sub, ?_⟩⟩
    change #(a.val.filter (x < ·)) = k - i.val
    have := split_card xa
    omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
    obtain ⟨e, he⟩ := (mem_filter.mp hp).2
    obtain ⟨f, hf⟩ := (mem_filter.mp hq).2
    obtain ⟨xa, xb, _, hI⟩ := pivot a b e he
    obtain ⟨xc, xd, _, hJ⟩ := pivot c d f hf
    obtain ⟨hl, hr⟩ := Prod.mk.inj heq
    have ac : a.val = c.val := by
      ext y
      have h1 := Finset.ext_iff.mp hl y
      have h2 := Finset.ext_iff.mp hr y
      simp only [mem_filter] at h1 h2
      grind
    have bd : b.val = d.val := by
      ext y
      have h1 := Finset.ext_iff.mp (e.trans f.symm) y
      have h2 := Finset.ext_iff.mp (hI.trans hJ.symm) y
      simp only [mem_union, mem_inter, ac] at h1 h2
      tauto
    exact Prod.ext (Subtype.ext ac) (Subtype.ext bd)
  · rintro ⟨L, R⟩ h
    obtain ⟨hl, hr⟩ := mem_product.mp h
    obtain ⟨sl, cl⟩ := mem_powersetCard.mp hl
    obtain ⟨sr, cr⟩ := mem_powersetCard.mp hr
    have lo (y) (hy : y ∈ L) := mem_filter.mp (sl hy)
    have hi (y) (hy : y ∈ R) := mem_filter.mp (sr hy)
    let A := insert x (L ∪ R)
    let B := insert x (U \ A)
    have xa : x ∈ A := mem_insert_self _ _
    have xb : x ∈ B := mem_insert_self _ _
    have sa : A ⊆ U := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact hx
      exact (mem_union.mp h).elim (fun hy => (lo y hy).1) (fun hy => (hi y hy).1)
    have e : A ∪ B = U := by
      ext y
      simp only [B, mem_insert, mem_union, mem_sdiff]
      grind
    have lA : A.filter (· < x) = L := by
      ext y
      simp only [A, mem_filter, mem_insert, mem_union]
      grind
    have rA : A.filter (x < ·) = R := by
      ext y
      simp only [A, mem_filter, mem_insert, mem_union]
      grind
    have ha : #A = k + 1 := by
      have := split_card xa
      rw [lA, rA, cl, cr] at this
      omega
    have hb : #B = k + 1 := by
      have nx : x ∉ U \ A := fun h => (mem_sdiff.mp h).2 xa
      unfold B
      rw [card_insert_of_notMem nx, card_sdiff_of_subset sa, hu, ha]
      omega
    have rb := lower_parts e (intersection ha hb hu e xa xb)
    rw [lA, cl, hL] at rb
    let a : Positions n (k + 1) := ⟨A, mem_powersetCard.mpr ⟨subset_univ _, ha⟩⟩
    let b : Positions n (k + 1) := ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hb⟩⟩
    have ra : positions a i = x := (rank_iff ha i x).mpr ⟨xa, lA ▸ cl⟩
    have rb' : positions b i = x := (rank_iff hb i x).mpr ⟨xb, by omega⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, e, ra.trans rb'.symm⟩, Prod.ext lA rA⟩

private theorem fixed_union {U : Finset (Fin n)} (hu : #U = 2 * k + 1) :
    ∑ p : Positions n (k + 1) × Positions n (k + 1) with p.1.val ∪ p.2.val = U,
      sameRank (positions p.1) (positions p.2) = 4 ^ k := by
  unfold sameRank
  rw [sum_comm, ← MetaMathlibExt.centralBinom_self_convolution k,
    ← Fin.sum_univ_eq_sum_range (fun i => i.centralBinom * (k - i).centralBinom)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, Nat.cast_id, filter_filter, rank_fiber hu i]

/-- For two ordered choices of `k+1` sites from `n`, restricted to pairs sharing exactly one
site, the total count of shared sites occurring at equal ranks is `choose n (2*k+1) * 4^k`.
Derived here by splitting their union around the shared site. -/
public theorem sum_sameRank_of_union_card (n k : ℕ) :
    ∑ p : Positions n (k + 1) × Positions n (k + 1) with #(p.1.val ∪ p.2.val) = 2 * k + 1,
      sameRank (positions p.1) (positions p.2) = n.choose (2 * k + 1) * 4 ^ k := by
  have h := sum_fiberwise_eq_sum_filter univ ((univ : Finset (Fin n)).powersetCard (2 * k + 1))
    (fun p : Positions n (k + 1) × Positions n (k + 1) => p.1.val ∪ p.2.val)
    (fun p => sameRank (positions p.1) (positions p.2))
  simp only [mem_powersetCard, subset_univ, true_and] at h
  rw [← h, sum_const_nat (m := 4 ^ k) (fun _ hu => fixed_union (mem_powersetCard.mp hu).2),
    card_powersetCard, card_univ, Fintype.card_fin]

end Cslib.Bioinformatics.Sketching.TensorEmbedding
