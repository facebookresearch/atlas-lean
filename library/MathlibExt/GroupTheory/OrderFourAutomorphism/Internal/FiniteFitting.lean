/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BaerSuzukiBinaryFinite
public import MathlibExt.GroupTheory.FittingSubgroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.NoncommPiCoprod
import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Canonical

/-!
# The Fitting subgroup of a finite group

The Fitting subgroup of a finite group `G` is the product of the largest normal `p`-subgroups
`pCore p G`. It is a nilpotent normal subgroup, and it contains its centralizer when `G` is soluble
(`centralizer_fittingSubgroup_le`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.FiniteFitting

open Subgroup
open MathlibExt.GroupTheory.NilpotentThreeConjugatesFittingKourovka17Problem40Wanted
  (fittingSubgroup)
open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory.Defs (pCore)
open HeinekenWitness.Key (core_isP le_core)
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A normal nilpotent subgroup lies in the Fitting subgroup. -/
theorem le_fittingSubgroup (W : Subgroup G) [hW : W.Normal] [hn : Group.IsNilpotent W] :
    W ≤ fittingSubgroup G :=
  le_iSup_of_le W (le_iSup_of_le hW (le_iSup_of_le hn le_rfl))

/-- The Fitting subgroup of a group is normal, by Mathlib's `Subgroup.iSup_normal`. -/
instance fittingSubgroup_normal : (fittingSubgroup G).Normal :=
  @iSup_normal _ _ _ _ fun _ => @iSup_normal _ _ _ _ fun hW => @iSup_normal _ _ _ _ fun _ => hW

variable [Finite G]

variable (G) in
/-- **The Fitting subgroup of a finite group** is the product of the largest normal `p`-subgroups,
over the primes dividing the order. -/
private theorem fittingSubgroup_eq :
    fittingSubgroup G = ⨆ p : (Nat.card G).primeFactors, pCore p G := by
  refine le_antisymm (iSup_le fun W => iSup_le fun hW => iSup_le fun hn => ?_)
    (iSup_le fun p => ?_)
  · let F : Subgroup G := ⨆ p : (Nat.card G).primeFactors, pCore p G
    have hF : ∀ (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal], IsPGroup p N → N ≤ F := by
      intro p hp N _ hN
      by_cases hd : p ∣ Nat.card G
      · have hm : p ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp.out, hd, Nat.card_pos.ne'⟩
        exact (le_core hN).trans
          (le_iSup (fun p : (Nat.card G).primeFactors => pCore p G) ⟨p, hm⟩)
      · rcases hN.card_eq_or_dvd with h | h
        · rw [card_eq_one.mp h]
          exact bot_le
        · exact absurd (h.trans (card_subgroup_dvd_card N)) hd
    let X : Subgroup W := F.subgroupOf W
    have hX : X.index = 1 := by
      by_contra h
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
      have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p W := Classical.arbitrary _
      have hPn : (P : Subgroup W).Normal :=
        P.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent
      have hPc : (P : Subgroup W).Characteristic := P.characteristic_of_normal hPn
      have hPN : ((P : Subgroup W).map W.subtype).Normal :=
        ConjAct.normal_of_characteristic_of_normal
      have hle : ((P : Subgroup W).map W.subtype) ≤ F := hF p _ (P.isPGroup.map W.subtype)
      have hPX : (P : Subgroup W) ≤ X := fun x hx => hle ⟨x, hx, rfl⟩
      exact P.not_dvd_index (hd.trans (index_dvd_of_le hPX))
    intro w hw
    have h1 : (⟨w, hw⟩ : W) ∈ X := (index_eq_one.mp hX) ▸ mem_top _
    exact h1
  · have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hn : Group.IsNilpotent (pCore p G) := (core_isP (G := G) (p : ℕ)).isNilpotent
    exact le_fittingSubgroup _

/-- The Fitting subgroup of a finite group lies in any subgroup that contains the largest normal
`p`-subgroups for all primes `p`. -/
theorem fittingSubgroup_le {X : Subgroup G} (h : ∀ p : ℕ, p.Prime → pCore p G ≤ X) :
    fittingSubgroup G ≤ X := by
  rw [fittingSubgroup_eq]
  exact iSup_le fun p => h p (Nat.prime_of_mem_primeFactors p.2)

/-- The Fitting subgroup of a finite group is nilpotent. -/
instance fittingSubgroup_nilpotent : Group.IsNilpotent (fittingSubgroup G) := by
  classical
  let H : (Nat.card G).primeFactors → Subgroup G := fun p => pCore p G
  have hcomm : Pairwise fun p r => ∀ x y : G, x ∈ H p → y ∈ H r → Commute x y := by
    intro p r hpr x y hx hy
    have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hr : Fact (r : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    exact commute_of_normal_of_disjoint _ _ inferInstance inferInstance
      (IsPGroup.disjoint_of_ne (p : ℕ) (r : ℕ) (fun h => hpr (Subtype.ext h)) _ _
        (core_isP _) (core_isP _)) x y hx hy
  have hnil : ∀ p, Group.IsNilpotent (H p) := fun p => by
    have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact (core_isP (G := G) (p : ℕ)).isNilpotent
  have hr : (noncommPiCoprod hcomm).range = fittingSubgroup G :=
    noncommPiCoprod_range.trans (fittingSubgroup_eq G).symm
  rw [← hr]
  exact Group.nilpotent_of_surjective _ (noncommPiCoprod hcomm).rangeRestrict_surjective

/-- An automorphism of a finite group maps its Fitting subgroup into itself. -/
theorem map_mem_fittingSubgroup (σ : MulAut G) {x : G} (hx : x ∈ fittingSubgroup G) :
    σ x ∈ fittingSubgroup G := by
  have hn : ((fittingSubgroup G).map (σ : G ≃* G).toMonoidHom).Normal :=
    fittingSubgroup_normal.map _ (σ : G ≃* G).surjective
  have hnil : Group.IsNilpotent ((fittingSubgroup G).map (σ : G ≃* G).toMonoidHom) :=
    Group.nilpotent_of_mulEquiv
      ((fittingSubgroup G).equivMapOfInjective _ (σ : G ≃* G).injective)
  exact le_fittingSubgroup ((fittingSubgroup G).map (σ : G ≃* G).toMonoidHom) ⟨x, hx, rfl⟩

/-- The `n`-th iterated commutator subgroup of `B`; for `n = 0` it is `B`. -/
private def iterComm (B : Subgroup G) : ℕ → Subgroup G
  | 0 => B
  | n + 1 => iterComm ⁅B, B⁆ n

omit [Finite G] in
/-- **The centralizer.** The Fitting subgroup of a soluble group contains its centralizer. -/
theorem centralizer_fittingSubgroup_le [hG : Group.IsSolvable G] :
    centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  have key : ∀ (n : ℕ) (B : Subgroup G), B.Normal → B ≤ centralizer (fittingSubgroup G : Set G) →
      iterComm B n = ⊥ → B ≤ fittingSubgroup G := by
    intro n
    induction n with
    | zero =>
      intro B _ _ hB
      rw [show B = ⊥ from hB]
      exact bot_le
    | succ n ih =>
      intro B hBn hBC hB
      have h1 : ⁅B, B⁆ ≤ fittingSubgroup G :=
        ih _ (commutator_normal B B) ((commutator_le_left B B).trans hBC) hB
      -- `B` centralizes its commutator subgroup
      have h2 : ⁅⁅B, B⁆, B⁆ = ⊥ := by
        rw [commutator_eq_bot_iff_le_centralizer]
        intro c hc b hb
        exact (hBC hb c (h1 hc)).symm
      have hBnil : Group.IsNilpotent B := (isNilpotent_iff_lowerCentralSeries B).mpr ⟨2, by
        rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero]
        exact h2⟩
      exact le_fittingSubgroup B
  obtain ⟨n, hn⟩ := hG.solvable
  refine key n _ inferInstance le_rfl ?_
  have h3 : ∀ (n k : ℕ) (B : Subgroup G), B ≤ Subgroup.derivedSeries G k →
      iterComm B n ≤ Subgroup.derivedSeries G (k + n) := by
    intro n
    induction n with
    | zero => exact fun k B hB => hB
    | succ n ih =>
      intro k B hB
      have h4 := ih (k + 1) ⁅B, B⁆ (by
        rw [Subgroup.derivedSeries_succ]
        exact commutator_mono hB hB)
      rwa [show k + 1 + n = k + (n + 1) by omega] at h4
  have h5 := h3 n 0 (centralizer (fittingSubgroup G : Set G)) (by simp)
  rw [zero_add, hn] at h5
  exact le_bot_iff.mp h5

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.FiniteFitting
