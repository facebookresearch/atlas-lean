/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ProductLines

/-!
# Reconstructing the full key-section decomposition
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select
open Subgroup hiding commutator
open scoped IsMulCommutative commutatorElement
variable {G : Type*} [Group G] {Y Z Q : Subgroup G} {ι : Type*} {W : ι → Subgroup G}

private theorem complement_in (U Z : Subgroup G) (hz : Elementary Z) :
    ∃ V : Subgroup G, V ≤ Z ∧ U ⊔ V = U ⊔ Z ∧ Disjoint U V := by
  have ab : IsMulCommutative Z := ⟨⟨fun x y => Subtype.ext (hz.1 _ x.property _ y.property).eq⟩⟩
  let K := U.subgroupOf Z
  obtain ⟨p, hp⟩ := elementary_retraction (fun z : Z => Subtype.ext (hz.2 _ z.property)) K
  let V := p.ker.map Z.subtype
  have hV : V ≤ Z := map_subtype_le _
  refine ⟨V, hV, (sup_le_sup_left hV U).antisymm (sup_le le_sup_left ?_), ?_⟩
  · intro x hx; let z : Z := ⟨x, hx⟩; let v := (p z).val⁻¹ * z
    have hv : v ∈ p.ker := by change p ((p z).val⁻¹ * z) = 1; rw [map_mul, map_inv,
      hp, inv_mul_cancel]
    have h := (U ⊔ V).mul_mem ((show U ≤ U ⊔ V from le_sup_left) (p z).property)
      ((show V ≤ U ⊔ V from le_sup_right) ⟨v, hv, rfl⟩)
    change (p z).val.val * ((p z).val⁻¹ * z).val ∈ U ⊔ V at h
    simpa only [coe_mul, coe_inv, mul_inv_cancel_left] using h
  · rw [disjoint_iff_inf_le]; rintro _ ⟨hu, ⟨z, hz, rfl⟩⟩
    let v : K := ⟨z, hu⟩
    exact congrArg (fun t : K => t.val.val) ((hp v).symm.trans hz)

private theorem atom_normal [Z.Normal] (a : Atoms Y Z Q ι W) (gen : Y ⊔ Q = ⊤) (i : ι) :
    (W i ⊔ Z : Subgroup G).Normal := by
  let D := W i ⊔ Z
  apply normalizer_eq_top_iff.mp; apply top_unique; rw [← gen, ← a.span]
  have nq : Q ≤ normalizer (Z : Set G) := (normalizer_eq_top_iff.mpr (inferInstance :
    Z.Normal)).ge.trans' le_top
  refine sup_le (sup_le ((show Z ≤ D from le_sup_right).trans le_normalizer) (iSup_le ?_))
    ((le_inf (a.norm i) nq).trans (inf_normalizer_le_normalizer_sup _ _))
  intro j; by_cases h : j = i
  · subst j
    exact (show W i ≤ D from le_sup_left).trans le_normalizer
  · exact le_normalizer_iff_commutator_le_right.mpr ((join_mod_normal (a.cross j i h)
      (commutator_le_right (W j) Z)).trans le_sup_right)

private theorem atom_line (a : Atoms (Key.R G) (J G) Q ι W) (i : ι) :
    lineOf (W i ⊔ J G) = powers (W i) := by
  let Z := J G; let D := W i ⊔ Z
  have wy : W i ≤ Key.R G := (le_iSup W i).trans (le_sup_right.trans a.span.le)
  have dy : D ≤ Key.R G := sup_le wy inf_le_left
  have cz : Commuting (W i) Z := fun w hw _ hz => mem_centralizer_iff.mp hz.2 w (wy hw)
  have hin : ⁅D, D⁆ ≤ W i := by
    apply commutator_le.mpr
    intro x hx y hy; obtain ⟨w, hw, z, hz, rfl⟩ := decompose_join cz hx
    have hc : Commute z y := (mem_centralizer_iff.mp hz.2 y (dy hy)).symm
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.mpr hc]
    obtain ⟨v, hv, t, ht, rfl⟩ := decompose_join cz hy
    simp only [mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (cz _ hw _ ht), mul_inv_cancel_right]
    exact (commutator_le_self _) (commutator_mem_commutator hw hv)
  have hline := (copied_line _ (a.iso i)).1
  refine le_antisymm (fun x hx => hline.ge ⟨hin hx.1, Set.centralizer_subset wy hx.2.2⟩) ?_
  apply le_inf _ (hline.le.trans (a.inside i))
  apply (Subgroup.closure_le _).mpr; rintro _ ⟨x, hx, rfl⟩
  exact commutator_mono (show W i ≤ D from le_sup_left) le_sup_left ((copy_derived
    (a.iso i)).2 x hx)

/-- Assemble actual factors over the derived center. Both independence hypotheses refer to the
same family: independence in the quotient follows from the center-block calculation, while the
last field of `Factors.append` is independence in the central elementary abelian group itself. -/
theorem realize_atoms [Finite ι] (a : Atoms (Key.R G) (J G) Q ι W)
    (hz : Elementary (J G)) (gen : Key.R G ⊔ Q = ⊤) (span : center G ⊔ (⨆ i, powers (W i)) = J G)
    (ind : ∀ i (s : Finset ι), i ∉ s → Disjoint (powers (W i)) (center G ⊔ s.sup (fun j =>
      powers (W j)))) : Factors G (Key.R G) (J G) := by
  classical
  let finIndex := Fintype.ofFinite ι
  have zn : (J G).Normal := by unfold J innerCenter; infer_instance
  let L (i : ι) := powers (W i)
  have acc (s : Finset ι) : Factors G (partialJoin (J G) W s) (partialJoin (center G) L s) := by
    induction s using Finset.induction_on with
    | empty => simpa only [partialJoin, Finset.sup_empty, sup_bot_eq] using (Factors.start (G := G))
    | @insert i s hi ih =>
      obtain ⟨U, hU, he, hd⟩ := complement_in (W i) (J G) hz
      obtain ⟨hc, hx⟩ := atom_independence a hi
      have hl := atom_line a i
      have ha := Factors.append ih (atom_normal a gen i) le_sup_right (sup_le
        ((le_iSup W i).trans (le_sup_right.trans a.span.le)) inf_le_left)
          (a.iso i) hU he.symm hd hx hc
        (hl.symm ▸ ind i s hi)
      rw [hl] at ha
      have hY : partialJoin (J G) W (insert i s) = (W i ⊔ J G) ⊔ partialJoin (J G) W s := by
        simp only [partialJoin, Finset.sup_insert]; rw [sup_assoc (W i),
          sup_left_idem, sup_left_comm]
      have hC : partialJoin (center G) L (insert i s) = L i ⊔ partialJoin (center G) L s := by
        simp only [partialJoin, Finset.sup_insert]; rw [sup_left_comm]
      rw [hY, hC]; exact ha
  have last := acc Finset.univ
  rwa [partialJoin, partialJoin, Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup,
    a.span, show center G ⊔ (⨆ i, L i) = J G from span] at last

end HeinekenWitness.Copies
