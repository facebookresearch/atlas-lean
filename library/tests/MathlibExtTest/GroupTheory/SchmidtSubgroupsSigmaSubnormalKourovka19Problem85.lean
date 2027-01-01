/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormalKourovka19Problem85

open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted
open MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormalKourovka19Problem85Wanted

-- Normal Schmidt subgroups give one-step chains. Recover cyclicity in the quotient itself.
example {I G : Type} {σ : I → Set ℕ} (hσ : IsPrimePartition σ) [Group G] [Finite G]
    (h : ∀ S : Subgroup G, IsSchmidtSubgroup S → S.Normal) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSigmaNilpotent σ N ∧ IsCyclic (G ⧸ N) := by
  have hs (S : Subgroup G) (hS : IsSchmidtSubgroup S) : IsSigmaSubnormal σ S := by
    refine ⟨1, fun k => if k = 0 then S else ⊤, rfl, rfl, ?_⟩
    intro k hk
    have hk' : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    exact ⟨le_top, Or.inl ((h S hS).subgroupOf ⊤)⟩
  obtain ⟨N, hn, hN, g, hg⟩ := schmidtSigmaSubnormalCyclicQuotient_holds I σ hσ G hs
  refine ⟨N, hn, hN, ⟨QuotientGroup.mk' N g, ?_⟩⟩
  intro u
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N u
  obtain ⟨k, hk⟩ := hg x
  have he := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).ge hk)
  rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at he
  exact ⟨k, he.symm⟩
