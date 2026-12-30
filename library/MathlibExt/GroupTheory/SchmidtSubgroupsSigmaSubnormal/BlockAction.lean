/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.BlockCore
public import MathlibExt.GroupTheory.SigmaNilpotent
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The product of the block cores and the complementary action

Conjugation on the other blocks by a primary subgroup factors through its image modulo
the block cores. When that image is normal, its action is faithful. Only lifts in the
chosen primary subgroup are used to define the action.
-/

open Subgroup
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal

variable {G H I : Type} [Group G] [Finite G] [Group H] {σ : I → Set ℕ}

/-- The join of the block cores for a prime partition of a finite group is `σ`-nilpotent. -/
public theorem sigmaNilpotent_block_cores (hσ : IsPrimePartition σ) :
    IsSigmaNilpotent σ (⨆ i, piCore (σ i) G : Subgroup G) := by
  classical
  let O (i : I) := piCore (σ i) G
  let F := ⨆ i, O i
  let J := Set.range O
  have : Finite J := Finite.of_injective (fun X : J => (X.val : Set G))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))
  let _ := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  choose b hb using fun k => (e k).property
  have hinj : Function.Injective b := fun k l h =>
    e.injective (Subtype.ext ((hb k).symm.trans ((congrArg O h).trans (hb l))))
  let P (k) := (O (b k)).subgroupOf F
  have hle (i) : O i ≤ F := le_iSup O i
  have hn (k) : (P k).Normal := inferInstance
  have hp (k) : IsPiSubgroup (σ (b k)) (P k) := by
    change IsPiNumber _ (Nat.card ((O (b k)).subgroupOf F))
    rw [Nat.card_congr (subgroupOfEquivOfLe (hle _)).toEquiv]
    exact piSubgroup_piCore _ _
  have hc : Pairwise fun k l => (Nat.card (P k)).Coprime (Nat.card (P l)) :=
    fun k l h => coprime_of_disjoint_support (hσ.2.1 _ _ (hinj.ne h)) (hp k) (hp l)
  have hd : Pairwise fun k l => ∀ x y, x ∈ P k → y ∈ P l → Commute x y :=
    fun k l h => commute_of_normal_of_disjoint _ _ (hn k) (hn l)
      (disjoint_of_coprime_natCard (hc h))
  let _ (k : Fin (Fintype.card J)) : Fintype (P k) := Fintype.ofFinite _
  have hi := independent_of_coprime_order hd (by simpa only [← Nat.card_eq_fintype_card] using hc)
  refine ⟨_, P, fun k => ⟨hn k, b k, hp k⟩, ?_, fun k => (hi k).eq_bot⟩
  apply map_subtype_inj.mp
  rw [map_iSup, Subgroup.map_top, range_subtype]
  have hmap (k) : (P k).map F.subtype = (e k).val :=
    (map_subgroupOf_eq_of_le (hle _)).trans (hb k)
  exact (iSup_congr hmap).trans ((e.iSup_comp (g := fun s : J => s.val)).trans
    (iSup_range' id O))

private theorem exists_other_blocks (hσ : IsPrimePartition σ) (i : I) :
    ∃ D : Subgroup G, D.Normal ∧ IsPiSubgroup (σ i)ᶜ D ∧
      piCore (σ i) G ⊔ D = ⨆ j, piCore (σ j) G := by
  let O (j : I) := piCore (σ j) G
  let s := O '' {j | j ≠ i}
  have hs : ∀ N ∈ s, N.Normal ∧ IsPiSubgroup (σ i)ᶜ N := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨inferInstance, fun p hp hd =>
      Set.disjoint_left.mp (hσ.2.1 _ _ hj) (piSubgroup_piCore (σ j) G p hp hd)⟩
  refine ⟨sSup s, sSup_normal _ fun N h => (hs N h).1, piSubgroup_sSup s hs, ?_⟩
  refine le_antisymm (sup_le (le_iSup O i) (sSup_le ?_)) (iSup_le ?_)
  · rintro _ ⟨j, -, rfl⟩
    exact le_iSup O j
  · intro j
    by_cases h : j = i
    · subst j; exact le_sup_left
    exact le_sup_of_le_right (le_sSup (s := s) ⟨j, h, rfl⟩)

private theorem kernel_of_conjugation {π : Set ℕ} {U F D : Subgroup G} [F.Normal] [D.Normal]
    (hU : IsPiSubgroup π U) (hD : IsPiSubgroup πᶜ D) (hs : piCore π G ⊔ D = F)
    (hn : (U ⊔ F).Normal) : U ⊓ F = U ⊓ centralizer (D : Set G) := by
  let O := piCore π G
  have ho := piSubgroup_piCore π G
  have hd : Disjoint O D := disjoint_of_coprime_natCard
    (coprime_of_disjoint_support disjoint_compl_right ho hD)
  have hle : U ⊓ F ≤ O := by
    have hif : IsPiNumber πᶜ (O.relIndex F) := by
      rw [← hs, relIndex_sup_left]
      exact piNumber_of_dvd hD (O.relIndex_dvd_card D)
    have hcop := coprime_of_disjoint_support disjoint_compl_right hU hif
    have hi := Nat.eq_one_of_dvd_coprimes hcop
      ((O.relIndex_dvd_card (U ⊓ F)).trans (card_dvd_of_le inf_le_left))
      (by
        rw [← relIndex_subgroupOf (inf_le_right : U ⊓ F ≤ F)]
        exact relIndex_dvd_index_of_normal _ _)
    exact fun x hx => (index_eq_one.mp hi).ge (mem_top (⟨x, hx⟩ : ↥(U ⊓ F : Subgroup G)))
  refine le_antisymm (le_inf inf_le_left (hle.trans ?_)) (le_inf inf_le_left ?_)
  · exact fun x hx => mem_centralizer_iff.mpr fun y hy =>
      (commute_of_normal_of_disjoint _ _ inferInstance inferInstance hd x y hx hy).eq.symm
  let C := (U ⊔ F) ⊓ centralizer (D : Set G)
  have hdc : D.subgroupOf C ≤ center C := fun x hx => mem_center_iff.mpr fun y =>
    Subtype.ext (mem_centralizer_iff.mp y.2.2 x hx).symm
  have hidx : IsPiNumber π (D.relIndex (U ⊔ F)) := by
    have hdf : D ≤ F := hs ▸ le_sup_right
    rw [← relIndex_mul_relIndex D F _ hdf le_sup_right, relIndex_sup_right]
    apply piNumber_mul _ (piNumber_of_dvd hU (F.relIndex_dvd_card U))
    rw [← hs, relIndex_sup_right]
    exact piNumber_of_dvd ho (D.relIndex_dvd_card O)
  have hc : IsPiNumber π (center C).index := piNumber_of_dvd hidx
    ((index_dvd_of_le hdc).trans (by
      change D.relIndex C ∣ D.relIndex (U ⊔ F)
      rw [← relIndex_subgroupOf (inf_le_left : C ≤ U ⊔ F)]
      exact relIndex_dvd_index_of_normal _ _))
  exact (le_piCore_of_center_index (inf_le_inf_right _ le_sup_left)
    (piNumber_of_dvd hU (card_dvd_of_le inf_le_left)) hc).trans (hs ▸ le_sup_left)

/-- Let `σ` partition the primes and let `f : G → H` be a group homomorphism with `G`
finite and kernel the product of the block cores of `G`. If `U` has order supported on one
block and `U.map f` is normal in `H`, then the image of `U` acts faithfully on a normal
subgroup `D` of `G` whose order is supported outside that block. Each element of the
image acts on `D` by conjugation by some element of `U`. -/
public theorem exists_faithful_action (hσ : IsPrimePartition σ) {i : I} {f : G →* H}
    (hk : f.ker = ⨆ j, piCore (σ j) G) {U : Subgroup G} (hU : IsPiSubgroup (σ i) U)
    (hn : (U.map f).Normal) :
    ∃ D : Subgroup G, D.Normal ∧ IsPiSubgroup (σ i)ᶜ D ∧
      ∃ ρ : U.map f →* MulAut D, Function.Injective ρ ∧
        ∀ t, ∃ y ∈ U, ∀ d : D, (ρ t d : G) = y * d * y⁻¹ := by
  obtain ⟨D, hdn, hd, hs⟩ := exists_other_blocks (G := G) hσ i
  have hnormal : (U ⊔ f.ker).Normal := by rw [← comap_map_eq]; infer_instance
  have he := kernel_of_conjugation hU hd (hs.trans hk.symm) hnormal
  let g := f.subgroupMap U
  let a : U →* MulAut D := MulAut.conjNormal.comp U.subtype
  have hga : g.ker = a.ker := by
    ext y
    have hy : g y = 1 ↔ (y : G) ∈ f.ker := ⟨fun h => congrArg Subtype.val h,
      fun h => Subtype.ext h⟩
    rw [MonoidHom.mem_ker, hy, MonoidHom.mem_ker]
    constructor
    · intro h
      have hc := (he.le ⟨y.2, h⟩).2
      exact MulEquiv.ext fun d => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
        (mem_centralizer_iff.mp hc d d.2).symm)
    · intro h
      refine (he.ge ⟨y.2, mem_centralizer_iff.mpr ?_⟩).2
      intro d hd
      have hfix := congrArg D.subtype (DFunLike.congr_fun h ⟨d, hd⟩)
      exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
  have hg := f.subgroupMap_surjective U
  let ρ := g.liftOfSurjective hg ⟨a, hga.le⟩
  have hρ (y : U) : ρ (g y) = a y :=
    g.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hg) ⟨a, hga.le⟩ y
  refine ⟨D, hdn, hd, ρ, (MonoidHom.ker_eq_bot_iff _).mp ?_, ?_⟩
  · refine (eq_bot_iff_forall _).mpr fun t ht => ?_
    obtain ⟨y, rfl⟩ := hg t
    exact MonoidHom.mem_ker.mp (hga.ge (MonoidHom.mem_ker.mpr
      ((hρ y).symm.trans (MonoidHom.mem_ker.mp ht))))
  · intro t
    obtain ⟨y, rfl⟩ := hg t
    exact ⟨y, y.2, fun d => by rw [hρ]; rfl⟩

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
