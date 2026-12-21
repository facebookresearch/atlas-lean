/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-! # Maximal subgroups of finite p-groups -/

public section

namespace Subgroup

variable {G : Type*} [Group G] {p n : ℕ}

/-- If `p` is prime and `G` has order `p ^ n` for a natural number `n`, then every maximal
subgroup `M` of `G` is normal and has index `p`. For `n = 0` there is no such `M`.

Source: Keith Conrad, *Subgroup series II* (p. 1; Theorem 2.2(2), p. 2; proof of Theorem 3.11,
p. 7) (not read; unverified).

Source: [J. S. Milne, *Group Theory*, version 4.01 (2025)
(Appendix A (Additional Exercises), Exercise 57)][milne2025gt] (not read; unverified). -/
theorem normal_and_index_eq_prime_of_isCoatom_of_card {M : Subgroup G}
    (hM : IsCoatom M) (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    M.Normal ∧ M.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ pow_ne_zero n hp.ne_zero)
  have hpG : IsPGroup p G := IsPGroup.iff_card.mpr ⟨n, hG⟩
  have : Group.IsNilpotent G := hpG.isNilpotent
  exact ⟨NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM,
    hpG.isCoatom_iff_index_eq_prime.mp hM⟩

end Subgroup
