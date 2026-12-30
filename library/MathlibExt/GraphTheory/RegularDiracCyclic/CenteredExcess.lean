/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CutExcess
import MathlibExt.GraphTheory.RegularDiracCyclic.SubsetImbalance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A centred binomial window for cut imbalance

The shifted difference of the two intersection counts has binomial multiplicities. A window
starting at its mean has uniformly positive mass.
-/

namespace Finset

/-- For a cut of `2n` vertices with larger side of size `n+k`, at least one twenty-fifth of
all subsets have excess on that side between `k` and `k+⌊√n/10⌋`. -/
public theorem card_centered_cut_excess {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (hn : 1 ≤ n) (hm : Fintype.card V = 2 * n) (A : Finset V) (ha : A.card = n + k) :
    2 ^ (2 * n) ≤ 25 * (univ.filter fun S : Finset V ↦ (S ∩ Aᶜ).card + k ≤ (S ∩ A).card ∧
      (S ∩ A).card ≤ (S ∩ Aᶜ).card + k + n.sqrt / 10).card := by
  let w := n.sqrt / 10
  let z (S : Finset V) := (S ∩ A).card + (Aᶜ \ S).card
  let J := (range (w + 1)).image (n + ·)
  have hJ (i : ℕ) : i ∈ J ↔ n ≤ i ∧ i ≤ n + w := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have h := mem_range.mp hj
      omega
    · rintro ⟨hl, hu⟩
      exact mem_image.mpr ⟨i - n, mem_range.mpr (by omega), by omega⟩
  have hcnt := sum_card_fiberwise_eq_card_filter (univ : Finset (Finset V)) J z
  have hz (i : ℕ) : (univ.filter (fun S : Finset V ↦ z S = i)).card = (2 * n).choose i := by
    simpa only [hm] using card_filter_cut_imbalance A i
  simp_rw [hz] at hcnt
  rw [show J = _ from rfl, sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)] at hcnt
  have hc := card_add_card_compl A
  rw [hm, ha] at hc
  have heq (S : Finset V) : z S ∈ J ↔ (S ∩ Aᶜ).card + k ≤ (S ∩ A).card ∧
      (S ∩ A).card ≤ (S ∩ Aᶜ).card + k + w := by
    rw [hJ]
    have h := card_inter_add_card_sdiff Aᶜ S
    rw [inter_comm] at h
    dsimp [z]; omega
  simp_rw [heq] at hcnt
  have hb := Nat.choose_sum_center_window (s := n) hn (fun j hj ↦ by omega)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul] at hb
  exact hcnt ▸ hb

end Finset
