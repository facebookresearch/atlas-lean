/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base
public import MathlibExt.GroupTheory.FiniteGroupFormationShared
import Mathlib.Data.SetLike.Fintype

/-!
# Sections of products of groups of bounded order

We describe the subgroups of such products by their separating homomorphisms.
Passing to quotients gives a class closed under subgroups, quotients, and finite
products. Its residual commutes with surjections.
-/

namespace DistinguishingSet

open Function Subgroup MathlibExt.GroupTheory.FiniteGroupFormationShared

variable {G H : Type} [Group G] [Group H] {d : ℕ}

/-- The surjections to finite groups of order at most `d` have trivial common kernel. -/
@[expose] public def SmallMaps (d : ℕ) (G : Type) [Group G] : Prop :=
  ∀ x : G, (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ d →
    ∀ f : G →* T, Surjective f → f x = 1) → x = 1

/-- A finite group is a bounded section at `d` if it is a quotient of a finite group
whose elements are separated by surjections to groups of order at most `d`. The
finiteness instance on the target gives the `FiniteGroupClass` signature required
by `residual`. -/
@[expose] public def BoundedSection (d : ℕ) (G : Type) [Group G] [_fin : Finite G] : Prop :=
  ∃ (U : Type) (_ : Group U) (_ : Finite U), SmallMaps d U ∧ ∃ f : U →* G, Surjective f

private theorem smallMaps_subgroup (h : SmallMaps d G) (K : Subgroup G) :
    SmallMaps d K := by
  intro x hx
  apply Subtype.ext
  apply h
  intro T _ _ hT f _
  let p := f.comp K.subtype
  exact congrArg Subtype.val (hx p.range (p.range.card_le_card_group.trans hT)
    p.rangeRestrict p.rangeRestrict_surjective)

variable [Finite G] [Finite H]

/-- A finite group of order at most `d` is a bounded section at `d`. -/
public theorem boundedSection_of_card (h : Nat.card G ≤ d) : BoundedSection d G :=
  ⟨G, inferInstance, inferInstance, fun _ hx => hx G h (.id G) surjective_id,
    .id G, surjective_id⟩

private theorem image_section (h : BoundedSection d G) (f : G →* H) (hf : Surjective f) :
    BoundedSection d H := by
  obtain ⟨U, _, _, hu, p, hp⟩ := h
  exact ⟨U, inferInstance, inferInstance, hu, f.comp p, hf.comp hp⟩

private theorem section_subgroup (h : BoundedSection d G) (K : Subgroup G) :
    BoundedSection d K := by
  obtain ⟨U, _, _, hu, p, hp⟩ := h
  exact ⟨K.comap p, inferInstance, inferInstance, smallMaps_subgroup hu _,
    p.subgroupComap K, p.subgroupComap_surjective K hp⟩

private theorem section_prod (hg : BoundedSection d G) (hh : BoundedSection d H) :
    BoundedSection d (G × H) := by
  obtain ⟨U, _, _, hu, p, hp⟩ := hg
  obtain ⟨V, _, _, hv, q, hq⟩ := hh
  refine ⟨U × V, inferInstance, inferInstance, ?_, p.prodMap q, ?_⟩
  · intro x hx
    exact Prod.ext
      (hu x.1 fun T _ _ ht f hf => hx T ht (f.comp (.fst U V)) (hf.comp Prod.fst_surjective))
      (hv x.2 fun T _ _ ht f hf => hx T ht (f.comp (.snd U V)) (hf.comp Prod.snd_surjective))
  · rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := hp x
    obtain ⟨v, rfl⟩ := hq y
    exact ⟨(u, v), rfl⟩

omit [Finite G] in
private theorem section_ker (f : G →* H) (h : BoundedSection d H) :
    BoundedSection d (G ⧸ f.ker) :=
  image_section (section_subgroup h f.range)
    (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom
    (QuotientGroup.quotientKerEquivRange f).symm.surjective

/-- The residual of a finite group for the class of bounded sections at `d`. -/
public abbrev sectionResidual (d : ℕ) (G : Type) [Group G] [Finite G] :=
  residual (BoundedSection d) G

public instance : (sectionResidual d G).Normal :=
  normal_iInf_normal fun _ => normal_iInf_normal fun h => normal_iInf_normal fun _ => h

/-- Factoring a finite group by the residual for bounded sections at `d` gives
a bounded section at `d`. -/
public theorem sectionResidual_quotient (d : ℕ) (G : Type) [Group G] [Finite G] :
    BoundedSection d (G ⧸ sectionResidual d G) := by
  obtain ⟨N, ⟨hn, hN⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun K : Subgroup G => ∃ _ : K.Normal, BoundedSection d (G ⧸ K)) (by
      have := QuotientGroup.subsingleton_quotient_top (G := G)
      refine ⟨⊤, inferInstance, G ⧸ (⊤ : Subgroup G), inferInstance, inferInstance,
        fun _ _ => Subsingleton.elim _ _, .id _, surjective_id⟩)
  have he : N = sectionResidual d G := by
    refine le_antisymm ?_ (iInf_le_of_le N (iInf_le_of_le hn (iInf_le _ hN)))
    refine le_iInf fun K => le_iInf fun hk => le_iInf fun hK => ?_
    let f := (QuotientGroup.mk' N).prod (QuotientGroup.mk' K)
    have hs := section_ker f (section_prod hN hK)
    have hker : f.ker = N ⊓ K := by simp [f, MonoidHom.ker_prod]
    have hle : N ≤ f.ker := hmin ⟨inferInstance, hs⟩ (hker.le.trans inf_le_left)
    exact hle.trans (hker.le.trans inf_le_right)
  exact image_section hN (QuotientGroup.quotientMulEquivOfEq he).toMonoidHom
    (QuotientGroup.quotientMulEquivOfEq he).surjective

/-- Any homomorphism between finite groups sends the residual for bounded sections
at `d` into the corresponding residual of its target. -/
public theorem sectionResidual_le_comap (d : ℕ) (f : G →* H) :
    sectionResidual d G ≤ (sectionResidual d H).comap f := by
  let p := (QuotientGroup.mk' (sectionResidual d H)).comp f
  have hs := section_ker p (sectionResidual_quotient d H)
  have hk : sectionResidual d G ≤ p.ker :=
    iInf_le_of_le p.ker (iInf_le_of_le p.normal_ker (iInf_le _ hs))
  exact fun x hx => (QuotientGroup.eq_one_iff (f x)).mp (hk hx)

/-- A surjection between finite groups sends the residual for bounded sections at
`d` onto the corresponding residual of its target. -/
public theorem sectionResidual_map (d : ℕ) (f : G →* H) (hf : Surjective f) :
    (sectionResidual d G).map f = sectionResidual d H := by
  refine le_antisymm (map_le_iff_le_comap.mpr (sectionResidual_le_comap d f)) ?_
  let K := (sectionResidual d G).map f
  have hn : K.Normal := Subgroup.Normal.map inferInstance f hf
  let p := (QuotientGroup.mk' K).comp f
  have hp : sectionResidual d G ≤ p.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (f x)).mpr ⟨x, hx, rfl⟩
  refine iInf_le_of_le K (iInf_le_of_le hn (iInf_le _ ?_))
  refine image_section (sectionResidual_quotient d G) (QuotientGroup.lift _ p hp) ?_
  intro y
  obtain ⟨x, rfl⟩ := ((QuotientGroup.mk'_surjective K).comp hf) y
  exact ⟨QuotientGroup.mk' _ x, rfl⟩

/-- If the residual for bounded sections at `d` of a finite group is trivial,
the group itself is a bounded section at `d`. -/
public theorem boundedSection_of_residual_eq_bot (h : sectionResidual d G = ⊥) :
    BoundedSection d G := by
  let e := (QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot
  exact image_section (sectionResidual_quotient d G) e.toMonoidHom e.surjective

/-- The residual for bounded sections at `d` lies in every normal subgroup
of a finite group whose quotient has order at most `d`. -/
public theorem sectionResidual_le_of_card {K : Subgroup G} [K.Normal]
    (h : Nat.card (G ⧸ K) ≤ d) : sectionResidual d G ≤ K :=
  iInf_le_of_le K (iInf_le_of_le ‹K.Normal› (iInf_le _ (boundedSection_of_card h)))

/-- A finite group of order at most `d` has trivial residual for bounded sections at `d`. -/
public theorem sectionResidual_eq_bot_of_card (h : Nat.card G ≤ d) :
    sectionResidual d G = ⊥ :=
  eq_bot_iff.mpr (sectionResidual_le_of_card
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective ⊥)).trans h))

end DistinguishingSet
