/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SideCount

/-!
# Independence of the power lines on each side of a normal product
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- The power subgroup of `S` is contained in `S`. -/
theorem pow_le_self (S : Subgroup G) : powers S ≤ S := (Subgroup.closure_le _).mpr
  (fun _ ⟨_x, hx, he⟩ => he ▸ S.pow_mem hx 11)

/-- The embedded center of a subgroup centralizes that subgroup. -/
theorem cen_comm (A : Subgroup G) : cen A ≤ centralizer (A : Set G) := by
  rintro _ ⟨z, hz, rfl⟩; exact mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val (mem_center_iff.mp hz ⟨y, hy⟩)

/-- The eleventh-power subgroup of a normal key factor's derived subgroup lies in its center when
that subgroup is equipped with a coordinate family. -/
theorem side_power_le (A : Subgroup G) [A.Normal] (ha : Member A) {Q : Subgroup G} (d :
    Family (der A) Q) :
    powers (der A) ≤ innerCenter (der A) := by
  have zn : (innerCenter (der A)).Normal := by unfold innerCenter; infer_instance
  rw [all_powers (family_atoms d) (side_elementary A ha)]
  exact iSup_le fun i => (copied_line _ (d.iso i)).1.le.trans (copy_center d i)

/-- The new family has the same number of lines as the original family. The upper bound on
its product order is attained, so the multiplication map is injective. -/
theorem side_packing [Finite G] (A : Subgroup G) [A.Normal] (ha : Member A) {Q :
    Subgroup G} (d : Family (der A) Q) :
    ∃ p : (∀ i, powers (d.W i)) →* G, Function.Injective p ∧ p.range = powers (der A) ∧
      (∀ i (v : powers (d.W i)), p (Pi.mulSingle i v) = v.val) ∧
        Disjoint (powers (der A)) (cen A) := by
  let Z := innerCenter (der A)
  have zn : Z.Normal := by unfold Z innerCenter; infer_instance
  let L (i : Fin d.n) := powers (d.W i)
  have hZ := side_elementary A ha
  have hL (i) : L i ≤ Z := (copied_line _ (d.iso i)).1.le.trans (copy_center d i)
  have cp : Pairwise (fun i j => ∀ (v : L i) (w : L j), Commute v.val w.val) :=
    fun i j _ v w => hZ.1 _ (hL i v.property) _ (hL j w.property)
  let p := MonoidHom.noncommPiCoprod (fun i => (L i).subtype) cp
  have hr : p.range = powers (der A) := (MonoidHom.noncommPiCoprod_range _).trans (by
    simp only [range_subtype]; exact (all_powers (family_atoms d) hZ).symm)
  have hle : p.range ≤ A := hr.le.trans ((pow_le_self _).trans (map_subtype_le _))
  have cs (u : cen A) (v : ∀ i, L i) : Commute u.val (p v) :=
    (mem_centralizer_iff.mp (cen_comm A u.property) _ (hle ⟨v, rfl⟩)).symm
  let m := (cen A).subtype.noncommCoprod p cs
  have hm : m.range = cen A ⊔ powers (der A) :=
    (MonoidHom.noncommCoprod_range _ _ cs).trans (by rw [range_subtype, hr])
  obtain ⟨hc, hgen⟩ := side_count A ha d
  have card : Nat.card (cen A × (∀ i, L i)) = Nat.card Z := by
    rw [Nat.card_prod, Nat.card_pi, hc]; simp [L, fun i => (copied_line _ (d.iso i)).2]
  have onto := m.rangeRestrict_surjective
  have heq := card.trans_le (card_le_of_le (hgen.trans hm.ge))
  have bij := (Nat.bijective_iff_surjective_and_card m.rangeRestrict).mpr ⟨onto,
    heq.antisymm (Nat.card_le_card_of_surjective _ onto)⟩
  have hin : Function.Injective m := fun x y h => bij.1 (Subtype.ext h)
  obtain ⟨_, ip, hd⟩ := (MonoidHom.noncommCoprod_injective _ _ cs).mp hin
  refine ⟨p, ip, hr, fun i v => MonoidHom.noncommPiCoprod_mulSingle _ _ _, ?_⟩
  rwa [range_subtype, hr, disjoint_comm] at hd

/-- Injective multiplication distinguishes a line from every join omitting its index. -/
theorem sep_lines {ι : Type*} [DecidableEq ι] (L : ι → Subgroup G) (p :
    (∀ i, L i) →* G) (hi : Function.Injective p)
    (hs : ∀ i (v : L i), p (Pi.mulSingle i v) = v.val) (i : ι) (s : Finset ι) (h :
      i ∉ s) : Disjoint (L i) (s.sup L) := by
  let K := (Pi.evalMonoidHom (fun j => L j) i).ker
  have hk : s.sup L ≤ K.map p := Finset.sup_le (fun j hj x hx => ⟨Pi.mulSingle j (⟨x, hx⟩ : L j),
    Pi.mulSingle_eq_of_ne (M := fun k => ↥(L k)) (fun (he : i = j) => h (he.symm ▸ hj)) _, hs j _⟩)
  rw [disjoint_iff_inf_le]; rintro x ⟨hx, hm⟩
  obtain ⟨z, hz, he⟩ := hk hm
  have heq := hi ((hs i ⟨x, hx⟩).trans he.symm)
  have hv := congrFun heq i; rw [Pi.mulSingle_eq_same] at hv
  exact congrArg Subtype.val (hv.trans (show z i = 1 from hz))

end HeinekenWitness.Copies
