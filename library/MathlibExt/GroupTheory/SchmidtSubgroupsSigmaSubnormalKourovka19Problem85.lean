/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KourovkaNotebookShared
public import MathlibExt.GroupTheory.SchmidtSubgroup
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.BlockAction
import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.Cyclic
import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.NilpotentQuotient

/-!
# σ-subnormal Schmidt subgroups and cyclic quotients

Let `σ` partition the primes and let `G` be a finite group in which every Schmidt subgroup
is `σ`-subnormal. The quotient by the product of the block cores is nilpotent. Each Sylow
subgroup of the quotient acts faithfully on the product of the cores outside its own block.
For a nontrivial Sylow subgroup `T`, choose `z` of prime order in its center. Restrict the
action to a subgroup minimal among the `z`-invariant subgroups on which `z` acts nontrivially.
Passing to its abelianization shows that `T` is cyclic.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormalKourovka19Problem85Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 19.85 (A. N.
Skiba). UnsolvedMath record UM-00701633 (`KOU-19.85`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A partition `σ` of the primes is a family `σ : I → Set ℕ` of nonempty, pairwise disjoint sets of
primes covering all primes; a positive integer (a finite group) is `σ`-primary when its prime
divisors (those of its order) lie in one block `σᵢ`. `σ`-subnormality is the chain condition of the
Archive text of 19.84, with the quotient `Aᵢ₊₁ / (Aᵢ)_{Aᵢ₊₁}` replaced by its order, the index of
the normal core. A Schmidt subgroup is a non-nilpotent subgroup all of whose proper subgroups are
nilpotent (`IsSchmidtSubgroup` of the Kourovka 18.30 entry, reused here); a finite group is
`σ`-nilpotent when it is a direct product of `σ`-primary groups (an internal direct product of
finitely many normal `σ`-primary subgroups). `G / N` cyclic is written as `G = ⋃ₖ gᵏ N` for some
`g`. Every partition `σ` is quantified. The `σ`-definitions are the shared ones in
`MathlibExt/GroupTheory/KourovkaNotebookShared.lean`.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted (piCore)
open MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted
  (IsSchmidtSubgroup)

/-- **Claim of Kourovka Problem 19.85.** The statement that for every partition $\sigma$ of the set
of all primes into nonempty pairwise disjoint blocks and every finite group $G$ in which every
Schmidt subgroup is $\sigma$-subnormal, $G$ has a normal $\sigma$-nilpotent subgroup $N$ such that
$G / N$ is cyclic: there is $g \in G$ such that every $x \in G$ satisfies $x g^{-k} \in N$ for some
integer $k$. The problem is due to A. N. Skiba. -/
def schmidtSigmaSubnormalCyclicQuotient : Prop :=
  ∀ (I : Type) (σ : I → Set ℕ), IsPrimePartition σ → ∀ (G : Type) [Group G] [Finite G],
    (∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S) →
    ∃ N : Subgroup G, N.Normal ∧ IsSigmaNilpotent σ N ∧
      ∃ g : G, ∀ x : G, ∃ k : ℤ, x * (g ^ k)⁻¹ ∈ N

private theorem cyclic_image {I G Q : Type} {σ : I → Set ℕ} (hσ : IsPrimePartition σ)
    [Group G] [Finite G] [Group Q] [Finite Q]
    (hG : ∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S)
    {f : G →* Q} (hf : Function.Surjective f) (hk : f.ker = ⨆ j, piCore (σ j) G) :
    IsCyclic Q := by
  have hnil := nilpotent_of_kills_block_cores hσ hG hf hk.ge
  have hn := ((Group.isNilpotent_of_finite_tfae (G := Q)).out 1 4).mp hnil
  have : IsZGroup Q := by
    constructor
    intro q hq T
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨U, rfl⟩ := Sylow.mapSurjective_surjective hf q T
    change IsCyclic ((U : Subgroup G).map f)
    rcases subsingleton_or_nontrivial ((U : Subgroup G).map f) with h | h
    · exact inferInstance
    obtain ⟨i, hi⟩ := hσ.2.2 q hq
    obtain ⟨D, -, hd, ρ, hinj, hl⟩ := exists_faithful_action hσ hk
      (piSubgroup_of_pGroup hi U.isPGroup) (hn q inferInstance (U.mapSurjective hf))
    obtain ⟨z, hzc, hz, hne, p, hp, hpq, M, hM, τ, ht, hmin⟩ :=
      exists_faithful_minimal_action hσ hG (U.isPGroup.map f) hd hi ρ hinj fun t => by
        obtain ⟨y, hy, he⟩ := hl t
        obtain ⟨k, hk⟩ := U.isPGroup ⟨y, hy⟩
        exact ⟨y, ⟨k, congrArg U.1.subtype hk⟩, he⟩
    have : Fact p.Prime := ⟨hp⟩
    have := hM.isNilpotent
    obtain ⟨n, he⟩ := IsPGroup.iff_card.mp hM
    refine cyclic_of_minimal_action τ ht hzc hne hz ?_ hmin
    rw [he]
    exact ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right n
  exact inferInstance

/--
**Finite groups with $\sigma$-subnormal Schmidt subgroups are $\sigma$-nilpotent-by-cyclic.** Let
$\sigma$ be a partition of the set of all primes into nonempty pairwise disjoint blocks, and let $G$
be a finite group in which every Schmidt subgroup is $\sigma$-subnormal. Then $G$ has a normal
$\sigma$-nilpotent subgroup $N$ such that $G / N$ is cyclic: there is $g \in G$ such that every
$x \in G$ satisfies $x g^{-k} \in N$ for some integer $k$. This answers Kourovka Notebook
Problem 19.85 in the affirmative.

Yi and Kamornikov prove that $G / F_\sigma(G)$ is cyclic, where $F_\sigma(G)$ is the largest normal
$\sigma$-nilpotent subgroup of $G$; for nilpotent $G$ one takes $N = G$. The case of the partition
of the primes into single primes was known before.

Source: Kourovka Notebook, Problem 19.85 (A. N. Skiba);
resolution: X. Yi and S. F. Kamornikov, Finite groups with σ-subnormal Schmidt subgroups,
J. Algebra 560 (2020), 181-191, main result, quoted as Lemma 8 (reference [11]) in A.
Ballester-Bolinches, S. F. Kamornikov and X. Yi, Finite groups with σ-subnormal Schmidt subgroups,
Bull. Malays. Math. Sci. Soc. (2022): if every Schmidt subgroup of a non-nilpotent group G is
σ-subnormal, then G / F_σ(G) is cyclic, F_σ(G) the largest normal σ-nilpotent subgroup,
https://doi.org/10.1007/s40840-022-01369-y.
-/
public theorem schmidtSigmaSubnormalCyclicQuotient_holds :
    schmidtSigmaSubnormalCyclicQuotient := by
  intro I σ hσ G _ _ hG
  let F := ⨆ i, piCore (σ i) G
  have hs := QuotientGroup.mk'_surjective F
  have := cyclic_image hσ hG hs (QuotientGroup.ker_mk' F)
  obtain ⟨u, hu⟩ := exists_zpow_surjective (G ⧸ F)
  obtain ⟨g, rfl⟩ := hs u
  refine ⟨F, inferInstance, sigmaNilpotent_block_cores hσ, g, fun x => ?_⟩
  obtain ⟨k, hk⟩ := hu (QuotientGroup.mk' F x)
  refine ⟨k, (QuotientGroup.ker_mk' F).le ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_inv_eq_one]
  exact hk.symm

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormalKourovka19Problem85Wanted
