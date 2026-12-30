/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkTerminal
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# A reusable payment area entirely on the new vertices of one packet
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem complete_supply {n r : ℕ} (hr : 0 < r) (U : Finset (Fin n))
    (T : Finset (Finset (Fin n))) (shapes : ∀ s ∈ T, s.card = r - 1) :
    U.card - (r - 1) * T.card ≤ (U.filter fun y ↦ ∀ s ∈ T, y ∉ s ∧
      insert y s ∈ Finset.univ.powersetCard r).card := by
  classical
  let used := T.biUnion id
  have size : used.card ≤ (r - 1) * T.card := Finset.card_biUnion_le.trans (by
    change (∑ s ∈ T, s.card) ≤ _
    rw [Finset.sum_congr rfl shapes, Finset.sum_const]; exact (Nat.mul_comm ..).le)
  have count := Finset.card_sdiff_add_card_inter U used
  have le := (Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := used))).trans size
  apply (show U.card - (r - 1) * T.card ≤ (U \ used).card by omega).trans (Finset.card_le_card ?_)
  intro y hy; obtain ⟨yu, free⟩ := Finset.mem_sdiff.mp hy
  refine Finset.mem_filter.mpr ⟨yu, fun s hs ↦ ?_⟩
  have ys : y ∉ s := fun hit ↦ free (Finset.mem_biUnion.mpr ⟨s,hs,hit⟩)
  exact ⟨ys, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem ys,shapes s hs]; omega⟩⟩

/-- **A fresh payment area for a bounded discrepancy packet.** Fix $1\le r\le q$, a
number $s$ of ordered payment blocks and a number $b$ of private letters. A sufficiently
large finite alphabet $Y$ contains $s$ disjoint ordered $r$-sets and $b$ distinct private
letters away from them. On the remaining nonprivate alphabet there is one auxiliary
family $A$ which uses no edge wholly inside the payment blocks. For every selection
of $r$-sets on the block letters of size divisible by $q$, that family together with
$A$ partitions into simple tight paths. This construction uses no original root letter.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: absorbers; fresh packet payment area)][glockKuhnLoOsthus2023]. -/
public theorem fresh_payment_area (r q s b : ℕ) (hr : 0 < r) (rq : r ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, ∀ Y : Finset (Fin n), m ≤ Y.card →
      ∃ (block : Fin s × Fin r ↪ Fin n) (p : Fin b ↪ Fin n) (A : Finset (Finset (Fin n))),
        let D := Finset.univ.image block
        let privateSet := Finset.univ.image p
        let cold := Y \ privateSet
        D ⊆ cold ∧ privateSet ⊆ Y ∧ (∀ e ∈ A, e ⊆ cold ∧ ¬e ⊆ D) ∧
        ∀ L ⊆ D.powersetCard r, q ∣ L.card → HasPathPartition r q (A ∪ L) := by
  classical
  obtain ⟨h, plant⟩ := plant_terminal_path_absorber_on_support r q (s * r) hr rq
  let m := s * r + b + h + (r - 1) * h + 1
  refine ⟨m, Nat.succ_pos _, ?_⟩
  intro n Y big
  obtain ⟨assign⟩ := Function.Embedding.nonempty_of_card_le (α := (Fin s × Fin r) ⊕ Fin b)
    (β := ↥Y) (by simp; dsimp only [m] at big; omega)
  let g := assign.trans (Function.Embedding.subtype (· ∈ Y))
  let block := Function.Embedding.inl.trans g
  let p := Function.Embedding.inr.trans g
  let D := Finset.univ.image block
  let K := Finset.univ.image p
  have incD : D ⊆ Y := by
    intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy; exact (assign (.inl i)).property
  have incK : K ⊆ Y := by
    intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy; exact (assign (.inr i)).property
  have sep : Disjoint D K := Finset.disjoint_left.mpr fun y hd hk ↦ by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd; obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hk
    exact Sum.inr_ne_inl (g.injective eq)
  have size : D.card = s * r := by
    dsimp only [D]; rw [Finset.card_image_of_injective _ block.injective]; simp
  have count : K.card = b := by
    dsimp only [K]; rw [Finset.card_image_of_injective _ p.injective]; simp
  let U := Y \ (D ∪ K)
  have room : h + (r - 1) * h ≤ U.card := by
    dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.union_subset incD incK),
      Finset.card_union_of_disjoint sep, size, count]; dsimp only [m] at big; omega
  have pos : 0 < n := (show 0 < m from Nat.succ_pos _).trans_le
    (big.trans (by simpa using Finset.card_le_univ Y))
  obtain ⟨A,_,_,place,_,pay⟩ := plant n (r - 1) pos D U size (Finset.disjoint_left.mpr fun y hy hd ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hd)) (Finset.univ.powersetCard r) room
      (fun T _ hs ↦ complete_supply hr U T hs)
  have cool : D ⊆ Y \ K := fun y hy ↦ Finset.mem_sdiff.mpr ⟨incD hy, Finset.disjoint_left.mp sep hy⟩
  refine ⟨block,p,A,cool,incK,fun e he ↦ ⟨(place e he).1.trans (Finset.union_subset cool ?_),
    (place e he).2⟩, pay⟩
  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_right

end MathlibExt.Combinatorics.UniversalCycles
