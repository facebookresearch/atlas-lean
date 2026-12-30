/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.FullFamily
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.StableNormalProduct

/-!
# The derived group of a five-core-free normal product of key groups
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key Remak Select
open Subgroup hiding commutator
variable {G : Type*} [Group G]

private theorem assemble {n : ℕ} (D : Fin n → Subgroup G) (Z Q : Subgroup G) [Z.Normal]
    (data : ∀ i, innerCenter (D i) = Z ∧ (∃ U :
      Subgroup G, Nonempty (D i ≃* P × U) ∧ Elementary U) ∧ Q ≤ normalizer (D i))
    (cross : ∀ i j, i ≠ j → ⁅D i, D j⁆ ≤ Z) : StableFull Z Q (Z ⊔ ⨆ i, D i) := by
  have acc (s : Finset (Fin n)) : StableFull Z Q (Z ⊔ s.sup D) ∧ ∀ i ∉ s, ⁅D i,
    Z ⊔ s.sup D⁆ ≤ Z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty, sup_bot_eq]; exact ⟨.start,
        fun _ _ => commutator_le_right _ _⟩
    | @insert i s hi ih =>
      obtain ⟨hz, ⟨u, he, hu⟩, hn⟩ := data i
      have hgen : Z ⊔ (insert i s).sup D = D i ⊔ (Z ⊔ s.sup D) := by rw [Finset.sup_insert]; ac_rfl
      rw [hgen]; refine ⟨.add ih.1 hz he hu hn (ih.2 i hi), ?_⟩
      intro j hj
      rw [Finset.mem_insert, not_or] at hj
      exact join_mod_normal (cross j i hj.1) (ih.2 j hj.2)
  simpa only [Finset.sup_univ_eq_iSup] using (acc Finset.univ).1

/-- Each normal key factor of a product of two such groups admits full preimages individually
stable under an ambient Sylow five-subgroup. -/
theorem product_blocks [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (Q : Sylow 5 G) : StableFull (innerCenter (der A)) Q.toSubgroup (der A) := by
  obtain ⟨n, F, bl, hn⟩ := individually_stable A B ha hb ht Q
  let D (i : Fin n) := (full F i).map A.subtype
  let Z := innerCenter (der A)
  have zn : Z.Normal := by unfold Z innerCenter; infer_instance
  have hZ : (J A).map A.subtype = Z := map_inside _ A.subtype_injective _
  have data (i : Fin n) : innerCenter (D i) = Z ∧ (∃ U :
    Subgroup G, Nonempty (D i ≃* P × U) ∧ Elementary U) ∧ Q.toSubgroup ≤ normalizer (D i) := by
    obtain ⟨w, u, hw, hu, hs, _, ⟨e⟩⟩ := bl i
    have heu := elementary_le (derived_center_elementary ha) hu
    refine ⟨(map_inside _ A.subtype_injective _).symm.trans ((congrArg (Subgroup.map A.subtype)
      (full_center F i hw hu hs)).trans hZ),
      ⟨u.map A.subtype, ⟨((full F i).equivMapOfInjective A.subtype A.subtype_injective).symm.trans
        (e.trans (hw.some.prodCongr (u.equivMapOfInjective A.subtype A.subtype_injective)))⟩,
          ?_⟩, hn i⟩
    exact ⟨fun _ ⟨v, hv, hv'⟩ _ ⟨w, hw, hw'⟩ => hv' ▸ hw' ▸ (heu.1 _ hv _ hw).map A.subtype,
      fun _ ⟨v, hv, hv'⟩ => hv' ▸ ((map_pow A.subtype _ _).symm.trans ((congrArg A.subtype
        (heu.2 _ hv)).trans (map_one _)))⟩
  have hcross (i j : Fin n) (hij : i ≠ j) : ⁅D i, D j⁆ ≤ Z := by
    rw [← hZ, ← Subgroup.map_commutator]; exact map_mono (full_cross F hij)
  have hs := assemble D Z Q.toSubgroup data hcross
  have he : Z ⊔ ⨆ i, D i = der A := by rw [← hZ, ← Subgroup.map_iSup, ← Subgroup.map_sup, full_span]
  rw [he] at hs; exact hs

/-- No factor-stability hypotheses are needed in the derived-group formula. -/
theorem product_derived [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (free : ∀ K : Subgroup G, K.Normal → IsPGroup 5 K → K = ⊥) (Q : Sylow 5 G) :
    ⁅Q.toSubgroup, Q.toSubgroup⁆ = ⊥ ∧ Key.R G = derivedJoin A B :=
  derived_of_stable A B ha hb ht free Q (product_blocks A B ha hb ht Q)
    (product_blocks B A hb ha ((sup_comm B A).trans ht) Q)

end HeinekenWitness.Orbit
