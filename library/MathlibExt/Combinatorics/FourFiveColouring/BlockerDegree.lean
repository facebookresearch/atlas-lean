/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RootedPairs

/-! Count single blockers via distinct residual pairs rather than their old witnesses. -/

@[expose] public section

namespace FourFiveColouring

namespace RootedPairs

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare JointOverlap

private def partners {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E)
    (e : E) := H.filter fun f => {e, f} ∈ FiniteNibble.residual C M H 2

private theorem image_partners {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E)
    (e : E) : (partners C M H e).image (fun f => {e, f}) = pairs C M H e := by
  apply Finset.ext
  intro S
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hf).2, mem_insert_self ..⟩
  · intro h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    obtain ⟨_,hsub,hcard⟩ := mem_filter.mp hr
    have hone : (S.erase e).card = 1 := by rw [card_erase_of_mem he, hcard]
    obtain ⟨f,hf⟩ := card_eq_one.mp hone
    have eq : {e,f} = S := by rw [← hf,insert_erase he]
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hsub (eq ▸ mem_insert_of_mem (mem_singleton_self f)),
      eq ▸ hr⟩,eq⟩

private theorem partners_card {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E)
    (e : E) : (partners C M H e).card = (pairs C M H e).card := by
  rw [← image_partners, card_image_iff.mpr]
  intro a ha b hb heq
  have ha' : e ≠ a := by
    rintro rfl
    have h := (mem_filter.mp (mem_filter.mp ha).2).2.2
    simp at h
  change ({e,a} : Finset E) = {e,b} at heq
  have h : a ∈ ({e,b} : Finset E) := heq ▸ mem_insert_of_mem (mem_singleton_self a)
  exact mem_singleton.mp ((mem_insert.mp h).resolve_left ha'.symm)

private theorem partners_disjoint {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (e : Label V C) :
    Disjoint (direct H e) (partners (system B) M H e) := by
  classical
  rw [disjoint_left]
  intro f hf hp
  obtain ⟨hi,_,hcard⟩ := mem_filter.mp (mem_filter.mp hp).2
  obtain ⟨T,hT,hEq⟩ := mem_image.mp hi
  have hef : e ≠ f := by rintro rfl; simp at hcard
  have hsub : ({e,f} : Finset _) ⊆ T := hEq ▸ sdiff_subset
  have hs : IsSquare T := (mem_filter.mp hT).2
  obtain ⟨_,_,_,_,_,_,hm,_⟩ := hs
  exact (mem_filter.mp hf).2 (hm e (hsub (mem_insert_self ..)) f
    (hsub (mem_insert_of_mem (mem_singleton_self f))) hef)

/-- **Decomposing the single-blocker count.** For any catalogue, old and available sets and root
$e$, the single-blocker count equals the direct support-blocker count plus the number of distinct
residual pair conflicts through $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem killers_card {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (Label V C))
    (e : Label V C) : (killers (chart V C).support (system B) M H e).card =
      (direct H e).card + (pairs (system B) M H e).card := by
  classical
  have hs : ((chart V C).support e).Nonempty := by
    apply card_pos.mp
    rw [support_eq, MarkedTriangleDegrees.card_gadgetSupport e.three e.inside e.different]
    decide
  have hEq : killers (chart V C).support (system B) M H e =
      direct H e ∪ partners (system B) M H e := by
    apply Finset.ext
    intro f
    simp only [FiniteNibble.killers, direct, partners, mem_filter, mem_union]
    constructor
    · rintro ⟨hH,rfl | ho | hr⟩
      · exact Or.inl ⟨hH, not_disjoint_iff.mpr (hs.imp fun _ hp => ⟨hp,hp⟩)⟩
      · exact Or.inl ⟨hH, ho⟩
      · exact Or.inr ⟨hH, hr⟩
    · rintro (⟨hH,ho⟩ | ⟨hH,hr⟩)
      · exact ⟨hH, Or.inr (Or.inl ho)⟩
      · exact ⟨hH, Or.inr (Or.inr hr)⟩
  rw [hEq, card_union_of_disjoint (partners_disjoint B M H e), partners_card]

end RootedPairs

end FourFiveColouring
