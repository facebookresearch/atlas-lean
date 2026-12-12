/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.ImaginarySplits
public import CSLibExt.Foundations.Nominal.PartitionBound

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded size of finite partitions over imaginary support systems

This module proves a partition-size bound, building on Klin, Lasota and Toruńczyk (FoSSaCS 2021),
over any deductively closed imaginary support system `DclSystem G Imag` (`DclSupport`,
`ImaginarySplits`):

* `dclPartitionSizeBound`: explicit bound relative to the supplied container function on the size
  of a finite partition from an equivariant, orbit-finite family of `DclFSSet`s, specializing
  definitionally to `partitionSizeBound` for `DclSystem.ofPerm`.
* `DclSystem.card_le_of_isFinitePartition`: for a `G`-invariant family with at most `l` orbits and
  least closed supports of size at most `d`, every finite partition into nonempty pairwise disjoint
  family members has at most `dclPartitionSizeBound sys.univBound l d` blocks.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- Numerical partition-size bound for a family invariant under the group action, with at most $l$
orbits and least closed supports of size at most $d$, using the support system’s container bound.
It applies to finite partitions into nonempty, pairwise disjoint family members covering the whole
space. -/
def dclPartitionSizeBound (univBound : ℕ → ℕ) (l d : ℕ) : ℕ :=
  let k := splitSupportBound (2 * d) l d
  2 * (l * (univBound k + 1) ^ d + 2 * k * (d + 1) * k)

namespace DclSystem

section Splits

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]
  [MulAction G X] [DclNominalSet G Imag X]

private theorem nat_le_of_two_pow_le_mul_pow_dcl {a d k n : ℕ}
    (h : 2 ^ n ≤ 2 ^ a * (d * n + 1) ^ k) :
    n ≤ 2 * (a + 2 * k * (d + 1) * k) := by
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, mul_one] at h
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  · let q : ℕ := n / (2 * k)
    have h2kq_le : 2 * k * q ≤ n := Nat.mul_div_le n (2 * k)
    have hn_lt : n < 2 * k * (q + 1) := by
      have hmod : n % (2 * k) < 2 * k := Nat.mod_lt n (by omega)
      have hdiv : 2 * k * q + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
      have hmul : 2 * k * (q + 1) = 2 * k * q + 2 * k := Nat.mul_succ _ _
      omega
    have hbase : d * n + 1 ≤ (2 * k * (d + 1)) * 2 ^ q := by
      have h1 : d * n + 1 ≤ (d + 1) * (n + 1) := by nlinarith
      calc d * n + 1 ≤ (d + 1) * (n + 1) := h1
        _ ≤ (d + 1) * (2 * k * (q + 1)) := Nat.mul_le_mul_left (d + 1) hn_lt
        _ = (2 * k * (d + 1)) * (q + 1) := by ring
        _ ≤ (2 * k * (d + 1)) * 2 ^ q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    have hpow : (d * n + 1) ^ k ≤ (2 * k * (d + 1)) ^ k * 2 ^ (k * q) := by
      calc (d * n + 1) ^ k ≤ ((2 * k * (d + 1)) * 2 ^ q) ^ k := Nat.pow_le_pow_left hbase k
        _ = (2 * k * (d + 1)) ^ k * (2 ^ q) ^ k := mul_pow _ _ _
        _ = (2 * k * (d + 1)) ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    let b := 2 * k * (d + 1)
    have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    have hle : 2 ^ n ≤ 2 ^ (a + b * k + k * q) := by
      calc 2 ^ n ≤ 2 ^ a * (d * n + 1) ^ k := h
        _ ≤ 2 ^ a * (b ^ k * 2 ^ (k * q)) := Nat.mul_le_mul_left _ hpow
        _ ≤ 2 ^ a * ((2 ^ b) ^ k * 2 ^ (k * q)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
        _ = _ := by rw [← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
    have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    have h2 : 2 * (k * q) ≤ n := by simpa only [Nat.mul_assoc] using h2kq_le
    change n ≤ 2 * (a + b * k)
    omega

/-- **Partition bound over `DclSystem`** (building on Klin, Lasota and Toruńczyk, FoSSaCS 2021):
for a `DclNominalSet` `X` over `(G, Imag)` with `[DecidableEq Imag]` and a `G`-invariant family `ℱ`
of `DclFSSet`s with at most `l` orbits under `G` and `(sys.dclSupp F).card ≤ d` for all `F ∈ ℱ`,
every finite partition `P ⊆ ℱ` of `X` into nonempty pairwise disjoint subsets has cardinality at
most `dclPartitionSizeBound sys.univBound l d`. -/
theorem card_le_of_isFinitePartition (sys : DclSystem G Imag)
    {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ d)
    {P : Finset (DclFSSet G Imag X)}
    (hPsub : (↑P : Set (DclFSSet G Imag X)) ⊆ ℱ)
    (hPne : ∀ F ∈ P, F.carrier.Nonempty)
    (hPdisj : (P : Set (DclFSSet G Imag X)).PairwiseDisjoint DclFSSet.carrier)
    (hPcov : (⋃ F ∈ P, F.carrier) = Set.univ) :
    P.card ≤ dclPartitionSizeBound sys.univBound l d := by
  classical
  let 𝒢 : Set (DclFSSet G Imag X) :=
    {H : DclFSSet G Imag X | IsSplit (DclFSSet.carrier '' ℱ) H.carrier H.carrierᶜ}
  have h𝒢_inv : ∀ g : G, ∀ {H}, H ∈ 𝒢 → g • H ∈ 𝒢 := by
    intro g H hH
    have h := isSplit_smul_dcl hℱinv g hH
    have hcompl : (g • H.carrier)ᶜ = g • H.carrierᶜ := by
      ext x
      rw [Set.mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem,
        Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff]
    change IsSplit (DclFSSet.carrier '' ℱ) (g • H.carrier) (g • H.carrier)ᶜ
    rwa [hcompl]
  have h𝒢_dim : ∀ H ∈ 𝒢, (sys.dclSupp H).card ≤ splitSupportBound (2 * d) l d := by
    intro H hH
    obtain ⟨S, hScl, hScard, hSU, -⟩ := sys.splits_support_card_le hℱinv hℱorb hℱdim hH
    have hS' : MulAction.Supports G (S : Set Imag) H := DclFSSet.supports_iff_carrier.mpr hSU
    exact (Finset.card_le_card (sys.dclSupp_subset_of_isClosed hScl hS')).trans hScard
  have h𝒢_orb : HasAtMostOrbits G 𝒢 (dclSplitOrbitBound sys.univBound l d) := by
    refine (sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim).of_injOn
      (f := fun H : DclFSSet G Imag X => (H.carrier, H.carrierᶜ)) ?_ ?_ ?_ h𝒢_inv
    · intro g H
      refine Prod.ext rfl ?_
      ext x
      change x ∈ (g • H.carrier)ᶜ ↔ x ∈ g • H.carrierᶜ
      rw [Set.mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem,
        Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff]
    · intro H hH
      exact hH
    · intro H₁ _ H₂ _ hEq
      exact DclFSSet.ext (congrArg Prod.fst hEq)
  let S : Finset Imag := P.biUnion fun F => sys.dclSupp F
  have hScl : sys.IsClosed S := IsClosed.biUnion P fun F _ => sys.isClosed_dclSupp F
  have hScard : S.card ≤ d * P.card := by
    calc S.card ≤ ∑ F ∈ P, (sys.dclSupp F).card := Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ P, d := Finset.sum_le_sum fun F hF => hℱdim F (hPsub hF)
      _ = P.card * d := by simp
      _ = d * P.card := Nat.mul_comm _ _
  have h𝒢_orb0 : HasAtMostOrbits (dclFixing G (∅ : Finset Imag)) 𝒢
      (dclSplitOrbitBound sys.univBound l d) := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := h𝒢_orb
    refine ⟨reps, hcard, hsub, fun H hH => ?_⟩
    obtain ⟨r, hr, g, rfl⟩ := hcov H hH
    exact ⟨r, hr, ⟨g, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  have h𝒢_orbS : HasAtMostOrbits (dclFixing G S) 𝒢
      (dclSplitOrbitBound sys.univBound l d * (S.card + 1) ^ splitSupportBound (2 * d) l d) := by
    have h := sys.hasAtMostOrbits_add_constants (C := ∅) S sys.isClosed_empty
      (by simpa using hScl) (fun π _ hH => h𝒢_inv π.1 hH) h𝒢_orb0
      (fun H hH => by simpa using h𝒢_dim H hH)
    rwa [Finset.empty_union] at h
  obtain ⟨oreps, horeps_card, -, horeps_cov⟩ := h𝒢_orbS
  have hmkH : ∀ 𝒰 ∈ P.powerset, ∃ H ∈ 𝒢, H.carrier = ⋃ F ∈ 𝒰, F.carrier := by
    intro 𝒰 h𝒰
    have h𝒰sub : 𝒰 ⊆ P := Finset.mem_powerset.mp h𝒰
    have hsplit : IsSplit (DclFSSet.carrier '' ℱ)
        (⋃ F ∈ 𝒰, F.carrier) (⋃ F ∈ P \ 𝒰, F.carrier) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hPcov]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, exists_prop]
        constructor
        · rintro (⟨F, hF, hx⟩ | ⟨F, ⟨hF, -⟩, hx⟩)
          · exact ⟨F, h𝒰sub hF, hx⟩
          · exact ⟨F, hF, hx⟩
        · rintro ⟨F, hF, hx⟩
          by_cases hFU : F ∈ 𝒰
          · exact Or.inl ⟨F, hFU, hx⟩
          · exact Or.inr ⟨F, ⟨hF, hFU⟩, hx⟩
      · rw [Set.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨F₁, hF₁, hx₁'⟩ := Set.mem_iUnion₂.mp hx₁
        obtain ⟨F₂, hF₂, hx₂'⟩ := Set.mem_iUnion₂.mp hx₂
        have ⟨hF₂P, hF₂not⟩ := Finset.mem_sdiff.mp hF₂
        exact Set.disjoint_left.mp (hPdisj (h𝒰sub hF₁) hF₂P fun h => hF₂not (h ▸ hF₁)) hx₁' hx₂'
      · refine ⟨𝒰.image DclFSSet.carrier, ?_, ?_⟩
        · intro K hK
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
          exact ⟨F, hPsub (h𝒰sub hF), rfl⟩
        · ext x
          simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
          exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩,
            fun ⟨F, hF, hx⟩ => ⟨F.carrier, ⟨F, hF, rfl⟩, hx⟩⟩
      · refine ⟨(P \ 𝒰).image DclFSSet.carrier, ?_, ?_⟩
        · intro K hK
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
          exact ⟨F, hPsub (Finset.mem_sdiff.mp hF).1, rfl⟩
        · ext x
          simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
          exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩,
            fun ⟨F, hF, hx⟩ => ⟨F.carrier, ⟨F, hF, rfl⟩, hx⟩⟩
    rw [eq_compl_of_partition hsplit.1 hsplit.2.1] at hsplit
    obtain ⟨S', -, -, hS'U, -⟩ := sys.splits_support_card_le hℱinv hℱorb hℱdim hsplit
    exact ⟨⟨⋃ F ∈ 𝒰, F.carrier, ⟨S', hS'U⟩⟩, hsplit, rfl⟩
  choose mkH hmkH_mem hmkH_carrier using hmkH
  have hpickRep : ∀ 𝒰 : ↥P.powerset, ∃ r ∈ oreps,
      mkH 𝒰.1 𝒰.2 ∈ MulAction.orbit (dclFixing G S) r :=
    fun 𝒰 => horeps_cov (mkH 𝒰.1 𝒰.2) (hmkH_mem 𝒰.1 𝒰.2)
  choose toRep htoRep_mem htoRep_orb using hpickRep
  have htoRep_inj : Function.Injective toRep := by
    intro 𝒰₁ 𝒰₂ hEq
    obtain ⟨π₁, hπ₁⟩ := htoRep_orb 𝒰₁
    obtain ⟨π₂, hπ₂⟩ := htoRep_orb 𝒰₂
    dsimp only at hπ₁ hπ₂
    rw [← hEq] at hπ₂
    let π : dclFixing G S := π₂ * π₁⁻¹
    have hπH : π • mkH 𝒰₁.1 𝒰₁.2 = mkH 𝒰₂.1 𝒰₂.2 := by
      dsimp only [π]
      rw [mul_smul, ← hπ₁, inv_smul_smul, hπ₂]
    apply Subtype.ext
    ext F
    have hmem_iff : ∀ (𝒰 : ↥P.powerset), F ∈ P →
        (F.carrier ⊆ (mkH 𝒰.1 𝒰.2).carrier ↔ F ∈ 𝒰.1) := by
      intro 𝒰 hFP
      rw [hmkH_carrier 𝒰.1 𝒰.2]
      refine ⟨fun hsub => ?_, fun hF𝒰 => Set.subset_iUnion₂_of_subset F hF𝒰 Set.Subset.rfl⟩
      obtain ⟨x, hxF⟩ := hPne F hFP
      obtain ⟨F', hF'𝒰, hxF'⟩ := Set.mem_iUnion₂.mp (hsub hxF)
      have hF'P : F' ∈ P := Finset.mem_powerset.mp 𝒰.2 hF'𝒰
      by_contra hFnot
      exact Set.disjoint_left.mp (hPdisj hFP hF'P fun h => hFnot (h ▸ hF'𝒰)) hxF hxF'
    have hF_iff : F ∈ P → (F ∈ 𝒰₁.1 ↔ F ∈ 𝒰₂.1) := by
      intro hFP
      have hπF : π • F = F := by
        apply sys.dclSupp_supports F π.1
        intro a ha
        exact dclFixing_apply_of_mem π
          (Finset.mem_biUnion.mpr ⟨F, hFP, Finset.mem_coe.mp ha⟩)
      rw [← hmem_iff 𝒰₁ hFP, ← hmem_iff 𝒰₂ hFP, ← hπH]
      refine ⟨fun hsub => ?_, fun hsub => ?_⟩
      · have h' := Set.smul_set_mono (a := π.1) hsub
        change (π • F).carrier ⊆ (π • mkH 𝒰₁.1 𝒰₁.2).carrier at h'
        rwa [hπF] at h'
      · have h' := Set.smul_set_mono (a := π.1⁻¹) hsub
        have hπinvF : π⁻¹ • F = F := by rw [inv_smul_eq_iff, hπF]
        change (π⁻¹ • F).carrier ⊆ (π⁻¹ • (π • mkH 𝒰₁.1 𝒰₁.2)).carrier at h'
        rwa [hπinvF, inv_smul_smul] at h'
    exact ⟨fun h => (hF_iff (Finset.mem_powerset.mp 𝒰₁.2 h)).mp h,
      fun h => (hF_iff (Finset.mem_powerset.mp 𝒰₂.2 h)).mpr h⟩
  have h2pow : 2 ^ P.card ≤ dclSplitOrbitBound sys.univBound l d *
      (d * P.card + 1) ^ splitSupportBound (2 * d) l d := by
    have hcard_le : P.powerset.card ≤ oreps.card := by
      let img : Finset (DclFSSet G Imag X) := Finset.univ.image toRep
      calc P.powerset.card = Fintype.card ↥P.powerset := (Fintype.card_coe _).symm
        _ = img.card := (Finset.card_image_of_injective Finset.univ htoRep_inj).symm
        _ ≤ oreps.card := Finset.card_le_card fun r hr => by
            obtain ⟨𝒰, -, rfl⟩ := Finset.mem_image.mp hr
            exact htoRep_mem 𝒰
    rw [Finset.card_powerset] at hcard_le
    calc 2 ^ P.card ≤ oreps.card := hcard_le
      _ ≤ dclSplitOrbitBound sys.univBound l d *
            (S.card + 1) ^ splitSupportBound (2 * d) l d := horeps_card
      _ ≤ dclSplitOrbitBound sys.univBound l d *
            (d * P.card + 1) ^ splitSupportBound (2 * d) l d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hScard) _)
  exact nat_le_of_two_pow_le_mul_pow_dcl h2pow

@[simp]
theorem dclPartitionSizeBound_ofPerm (Atom : Type*) [Infinite Atom] [DecidableEq Atom] (l d : ℕ) :
    dclPartitionSizeBound (ofPerm Atom).univBound l d = partitionSizeBound l d := rfl

end Splits

end DclSystem

end Cslib.Nominal
