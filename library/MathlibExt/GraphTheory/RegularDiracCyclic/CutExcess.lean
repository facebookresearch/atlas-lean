/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.BinomialWindow
import MathlibExt.GraphTheory.RegularDiracCyclic.SubsetImbalance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A one-sided window for random cut excess

The exact cut-imbalance count and a finite binomial window bound give a uniform positive
proportion of samples with a small prescribed sign of imbalance.
-/

namespace Finset

/-- If either side of a cut of `2n` vertices differs from `n` by at most `⌊√n⌋/20`, at least
one twenty-fifth of all subsets have a nonnegative excess on the designated side of at most
`⌊√n⌋/10`. -/
public theorem card_small_cut_excess {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 1 ≤ n) (hm : Fintype.card V = 2 * n) (A : Finset V)
    (ha : 20 * ((A.card - n) + (n - A.card)) ≤ n.sqrt) :
    2 ^ (2 * n) ≤ 25 * (univ.filter fun S : Finset V ↦ (S ∩ Aᶜ).card ≤ (S ∩ A).card ∧
      (S ∩ A).card ≤ (S ∩ Aᶜ).card + n.sqrt / 10).card := by
  let s := Aᶜ.card
  let w := n.sqrt / 10
  let z (S : Finset V) := (S ∩ A).card + (Aᶜ \ S).card
  let J := (range (w + 1)).image (s + ·)
  have hJ (i : ℕ) : i ∈ J ↔ s ≤ i ∧ i ≤ s + w := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have h := mem_range.mp hj
      omega
    · rintro ⟨hl, hu⟩
      exact mem_image.mpr ⟨i - s, mem_range.mpr (by omega), by omega⟩
  have hcnt := sum_card_fiberwise_eq_card_filter (univ : Finset (Finset V)) J z
  have hz (i : ℕ) : (univ.filter (fun S : Finset V ↦ z S = i)).card = (2 * n).choose i := by
    simpa only [hm] using card_filter_cut_imbalance A i
  simp_rw [hz] at hcnt
  rw [show J = _ from rfl, sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)] at hcnt
  have heq (S : Finset V) : z S ∈ J ↔ (S ∩ Aᶜ).card ≤ (S ∩ A).card ∧
      (S ∩ A).card ≤ (S ∩ Aᶜ).card + w := by
    rw [hJ]
    have h := card_inter_add_card_sdiff Aᶜ S
    rw [inter_comm] at h
    dsimp [z, s]
    omega
  simp_rw [heq] at hcnt
  have hsize := card_add_card_compl A
  rw [hm] at hsize
  have hb := Nat.choose_sum_center_window (s := s) hn (fun j hj ↦ by dsimp [s]; omega)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul] at hb
  exact hcnt ▸ hb

end Finset
