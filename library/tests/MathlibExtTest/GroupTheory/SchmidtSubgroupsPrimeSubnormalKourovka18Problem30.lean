/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30

/-! # Tests for `MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30` -/

namespace MathlibExtTest.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30

open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

/-- The whole group is `ℙ`-subnormal: the chain may be empty. -/
example {G : Type} [Group G] : IsPSubnormal (⊤ : Subgroup G) :=
  .refl

/-- One step suffices for a subgroup of prime index. -/
example {G : Type} [Group G] (H : Subgroup G) (hH : H.index.Prime) : IsPSubnormal H :=
  .single ⟨le_top, by rwa [Subgroup.relIndex_top_right]⟩

/-- A maximal subgroup whose index is not prime is not `ℙ`-subnormal. -/
example {G : Type} [Group G] (H : Subgroup G) (hH : IsCoatom H) (hi : ¬ H.index.Prime) :
    ¬ IsPSubnormal H := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨K, hHK, -⟩
  · exact hH.1 rfl
  · rcases hH.le_iff.mp hHK.1 with rfl | rfl
    · exact hi (by simpa using hHK.2)
    · exact Nat.not_prime_one (by simpa using hHK.2)

/-- The insoluble symmetric group of degree five has a Schmidt subgroup which is not
`ℙ`-subnormal. -/
example : ∃ H : Subgroup (Equiv.Perm (Fin 5)), IsSchmidtSubgroup H ∧ ¬ IsPSubnormal H := by
  by_contra! h
  exact Equiv.Perm.not_isSolvable_fin_5 (schmidtSubgroupsPSubnormalImpliesSoluble_holds _ h)

/-- In the symmetric group of degree three a Schmidt subgroup is the whole group, so the theorem
applies. -/
example : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  refine schmidtSubgroupsPSubnormalImpliesSoluble_holds _ fun H hH => ?_
  by_cases hT : H = ⊤
  · exact hT ▸ .refl
  refine (hH.1 ?_).elim
  have hc : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hd : Nat.card H ∣ 6 := hc ▸ H.card_subgroup_dvd_card
  have hne : Nat.card H ≠ 6 := fun h => hT (H.eq_top_of_card_eq (h.trans hc.symm))
  have hle : Nat.card H ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hcase : Nat.card H = 2 ^ 0 ∨ Nat.card H = 2 ^ 1 ∨ Nat.card H = 3 ^ 1 := by
    interval_cases Nat.card H <;> simp_all
  rcases hcase with h | h | h
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.of_card h).isNilpotent
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.of_card h).isNilpotent
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (IsPGroup.of_card h).isNilpotent

end MathlibExtTest.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30
