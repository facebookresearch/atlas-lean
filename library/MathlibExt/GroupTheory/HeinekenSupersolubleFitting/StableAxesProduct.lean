/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SylowPieces

/-!
# Individual Sylow stability in both normal factors of the product
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key Select Remak
open Subgroup hiding commutator
open scoped Pointwise
variable {G : Type*} [Group G]

private theorem normalizes_of_fixed {A : Subgroup G} [A.Normal] (D : Subgroup A) {g : G}
    (h : D.map (quoConj A g).toMonoidHom = D) : g ∈ normalizer (D.map A.subtype : Subgroup G) := by
  apply mem_normalizer_iff.mpr
  intro x
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, h ▸ (mem_map_of_mem (quoConj A g).toMonoidHom hv), rfl⟩
  · rintro ⟨v, hv, he⟩
    obtain ⟨w, hw, hew⟩ := (show v ∈ D.map (quoConj A g).toMonoidHom from h.symm ▸ hv)
    exact ⟨w, hw, (MulAut.conj g).injective ((congrArg Subtype.val hew).trans he)⟩

/-- The actual Sylow subgroup normalizes every full preimage, including when one normal
factor contains the other. This needs no assumption about the five-core. -/
theorem individually_stable [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (Q : Sylow 5 G) : ∃ (n : ℕ) (E : V (Fin n) ≃* bar A),
      (∀ i : Fin n, ∃ W U : Subgroup A, Nonempty (W ≃* P) ∧ U ≤ J A ∧ W ⊔ U =
        full E i ∧ Disjoint W U ∧
      Nonempty (full E i ≃* W × U)) ∧ ∀ i, Q.toSubgroup ≤ normalizer ((full E i).map A.subtype :
        Subgroup G) := by
  obtain ⟨n, E, blocks, perm⟩ := sylow_full_preimages A ha Q
  refine ⟨n, E, blocks, fun i => ?_⟩
  obtain ⟨W, U, hw, _, hD, _, _⟩ := blocks i
  let l := W.subtype.comp hw.some.symm.toMonoidHom
  have hl : l.range ≤ full E i :=
    fun _ ⟨v, hv⟩ => hv ▸ ((show W ≤ W ⊔ U from le_sup_left).trans hD.le (hw.some.symm v).property)
  have il := W.subtype_injective.comp hw.some.symm.injective
  have one (T : Subgroup G) [T.Normal] (hk : Member T) :
    Q.toSubgroup ⊓ T ≤ normalizer ((full E i).map A.subtype : Subgroup G) := by
    rintro g ⟨hg, hT⟩
    let y : T := ⟨g, hT⟩
    apply normalizes_of_fixed
    apply no_move ha hk E y (fifth_inter hk Q y hg) i l il hl
    intro k
    have h := perm ((⟨g, hg⟩ : Q) ^ k.val) i
    change ∃ j, (full E i).map (quoConj A (g ^ k.val)).toMonoidHom = _ at h
    simpa only [quoConj, map_pow] using h
  exact (sylow_inter_join A B ha hb ht Q).symm.trans_le (sup_le (one A ha) (one B hb))

end HeinekenWitness.Orbit
