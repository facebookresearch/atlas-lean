/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsSubnormal

/-! # Subnormal Hall subgroups -/

namespace Subgroup.IsSubnormal

variable {G : Type*} [Group G] {H X : Subgroup G}

private lemma le_of_coprime_card_index (hH : H.IsSubnormal)
    (hcop : (Nat.card X).Coprime H.index) : X ≤ H := by
  induction hH with
  | top => exact le_top
  | step H K hHK _ hN ih =>
    have hXK : X ≤ K := ih (hcop.of_dvd_right (index_dvd_of_le hHK))
    -- Inside K, normality of H makes [X : X ∩ H] divide [K : H].
    have hdvd : H.relIndex X ∣ H.relIndex K := by
      rw [← relIndex_subgroupOf hXK]
      exact (H.subgroupOf K).relIndex_dvd_index_of_normal (X.subgroupOf K)
    exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop (H.relIndex_dvd_card X)
      (hdvd.trans (relIndex_dvd_index_of_le hHK)))

/-- **Subnormal Hall subgroups are normal.** Let $H$ be a subgroup of a finite group $G$.
Suppose there is a finite chain of subgroups from $H$ to $G$, each normal in the next.
If the order $|H|$ is coprime to the index $[G : H]$, then $H$ is normal in $G$.
The chain may have length zero, and the trivial subgroup is allowed.

Source: I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92,
American Mathematical Society, 2008. -/
public theorem normal_of_coprime_card_index [Finite G] (hH : H.IsSubnormal)
    (hcop : (Nat.card H).Coprime H.index) : H.Normal := by
  have unique (X : Subgroup G) (hcard : Nat.card X = Nat.card H) : X = H := by
    refine eq_of_le_of_card_ge (hH.le_of_coprime_card_index ?_) hcard.ge
    rwa [hcard]
  refine normal_iff_map_conj_eq.mpr fun g ↦ unique _ ?_
  rw [card_map_of_injective (MulAut.conj g).injective]

end Subgroup.IsSubnormal
