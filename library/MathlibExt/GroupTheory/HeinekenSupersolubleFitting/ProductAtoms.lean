/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CrossCenters

/-!
# Copied factors centralize one another modulo the centers of the two derived groups
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Remak Select Orbit
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G] {S Q : Subgroup G}

/-- Every element of a lifted copy maps to its own quotient axis. -/
theorem on_axis (d : Family S Q) (i : Fin d.n) {x : S} (hx : x.val ∈ d.W i) : d.f x ∈ axis i := by
  have h : x.val ∈ pre S d.f (axis i) :=
    ((show d.W i ≤ d.W i ⊔ innerCenter S from le_sup_left).trans (d.axis_eq i).le) hx
  obtain ⟨v, hv, he⟩ := h; exact (Subtype.ext he : v = x) ▸ hv

/-- Distinct copies in one family commute modulo the center of the subgroup they decompose. -/
theorem copy_cross (d : Family S Q) {i j : Fin d.n} (hij : i ≠ j) :
    ⁅d.W i, d.W j⁆ ≤ innerCenter S := by
  apply commutator_le.mpr; intro x hx y hy
  let v : S := ⟨x, copy_le d i hx⟩; let w : S := ⟨y, copy_le d j hy⟩
  obtain ⟨v', hv⟩ := on_axis d i (x := v) hx; obtain ⟨w', hw⟩ := on_axis d j (x := w) hy
  have ht : ⁅v, w⁆ ∈ center S := d.ker.le (by
    change d.f ⁅v, w⁆ = 1; rw [map_commutatorElement, ← hv, ← hw]
    exact commutatorElement_eq_one_iff_commute.mpr (Pi.mulSingle_commute (f :=
      fun _ : Fin d.n => PQ) hij v' w'))
  exact ⟨(⁅v, w⁆ : S).property, mem_centralizer_iff.mpr (fun z hz =>
    congrArg Subtype.val (mem_center_iff.mp ht ⟨z, hz⟩))⟩

/-- The center of each copy belongs to the center of the subgroup being decomposed. -/
theorem copy_center (d : Family S Q) (i : Fin d.n) : innerCenter (d.W i) ≤ innerCenter S := by
  rintro x ⟨hx, hc⟩; let W := d.W i; let e := (d.iso i).some
  let w : W := ⟨x, hx⟩
  have hw : w ∈ center W := mem_center_iff.mpr fun v =>
    Subtype.ext (mem_centralizer_iff.mp hc _ v.property)
  have he : e w ∈ center P := map_center_eq e ▸ mem_map_of_mem e.toMonoidHom hw
  rw [center_P] at he; obtain ⟨k, hk⟩ := he
  obtain ⟨u, hu⟩ := ZMod.castHom_surjective (by decide : 11 ∣ 121) k.toAdd
  let p : P := ⟨0, 0, 0, u⟩
  have hp : p ^ 11 = e w := (eleventh_power p).trans ((congrArg zP hu).trans hk)
  let v : S := ⟨(e.symm p).val, copy_le d i (e.symm p).property⟩
  have hv : v ^ 11 ∈ center S :=
    d.ker.le (by change d.f (v ^ 11) = 1; rw [map_pow]; exact funext (fun j => center_exp _))
  have hval : (v ^ 11 : S).val = x := congrArg W.subtype (e.injective (show e ((e.symm p) ^ 11) =
    e w by rw [map_pow, e.apply_symm_apply, hp]))
  refine hval ▸ (show (v ^ 11 : S).val ∈ innerCenter S from ⟨(v ^ 11 :
    S).property, mem_centralizer_iff.mpr
    (fun z hz => congrArg Subtype.val (mem_center_iff.mp hv ⟨z, hz⟩))⟩)

/-- A family of operator-stable copies generating `Y` together with `Z`, with central intrinsic
lines and mixed commutators in `Z`. -/
structure Atoms (Y Z Q : Subgroup G) (ι : Type*) (W : ι → Subgroup G) : Prop where
  /-- Each atom is isomorphic to the coordinate eleven-group. -/
  iso : ∀ i, Nonempty (W i ≃* P)
  /-- The operators normalize each atom. -/
  norm : ∀ i, Q ≤ normalizer (W i)
  /-- Each atom's own center lies in `Z`. -/
  inside : ∀ i, innerCenter (W i) ≤ Z
  /-- Distinct atoms commute modulo `Z`. -/
  cross : ∀ i j, i ≠ j → ⁅W i, W j⁆ ≤ Z
  /-- The atoms together with `Z` generate `Y`. -/
  span : Z ⊔ (⨆ i, W i) = Y
  /-- The subgroup `Z` lies in the center of `Y`. -/
  cent : Z ≤ innerCenter Y

/-- The join of the centers of the two embedded derived groups. -/
abbrev Cjoin (A B : Subgroup G) := innerCenter (der A) ⊔ innerCenter (der B)
/-- The combined index set: all first-side factors and the second-side factors centralized by `L`.
-/
abbrev Ind {Y T : Subgroup G} (a : Family S Q) (b : Family Y T) (L : Subgroup G) :=
  Fin a.n ⊕ {i // ⁅b.W i, L⁆ = ⊥}

/-- In a normal product of key groups, all first-side copies and the inactive second-side copies
give atoms for the derived join over the join of the two derived centers, under the stated mixed
commutator bound. -/
theorem product_atoms [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (T : Sylow 5 G) (a : Family (der A) T.toSubgroup) (b :
      Family (der B) T.toSubgroup)
    (hk : ∀ i, ⁅b.W i, T.toSubgroup ⊓ A⁆ = ⊥ → ⁅b.W i, der A⁆ ≤ innerCenter (der B)) :
    let I := Fin a.n ⊕ {i // ⁅b.W i, T.toSubgroup ⊓ A⁆ = ⊥}
    let W : I → Subgroup G := Sum.elim a.W (fun i => b.W i.val)
    Atoms (derivedJoin A B) (Cjoin A B) T.toSubgroup I W := by
  let K := T.toSubgroup ⊓ A; let I := Fin a.n ⊕ {i // ⁅b.W i, K⁆ = ⊥}
  let W : I → Subgroup G := Sum.elim a.W (fun i => b.W i.val)
  let C := Cjoin A B; let Y := derivedJoin A B
  have sb := split_side B A hb ha T b hk
  have wle (i : I) : W i ≤ Y := Sum.recOn i (fun j => (copy_le a j).trans le_sup_left)
    (fun j => (copy_le b j.val).trans le_sup_right)
  have cy : C ≤ Y := sup_le_sup inf_le_left inf_le_left
  have cent (U V : Subgroup G) (h : ⁅U, innerCenter V⁆ = ⊥) :
    innerCenter V ≤ centralizer (U ⊔ V : Subgroup G) := by
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm,
      commutator_eq_bot_iff_le_centralizer]
    exact sup_le (commutator_eq_bot_iff_le_centralizer.mp h)
      (commutator_eq_bot_iff_le_centralizer.mp
      ((commutator_comm _ _).trans (commutator_eq_bot_iff_le_centralizer.mpr inf_le_right)))
  have ca : innerCenter (der A) ≤ centralizer (Y : Set G) := by
    change innerCenter (der A) ≤ centralizer (der A ⊔ der B : Subgroup G)
    rw [sup_comm]; exact cent _ _ (cross_center B A hb ha ((sup_comm B A).trans ht) T)
  have cs : C ≤ innerCenter Y := le_inf cy (sup_le ca (cent _ _ (cross_center A B ha hb ht T)))
  change Atoms Y C T.toSubgroup I W
  refine ⟨fun i => Sum.recOn i a.iso (fun j => b.iso j.val),
    fun i => Sum.recOn i a.norm (fun j => b.norm j.val),
    fun i => Sum.recOn i (fun j => (copy_center a j).trans le_sup_left) (fun j =>
      (copy_center b j.val).trans le_sup_right), ?_, ?_, cs⟩
  · rintro (i|i) (j|j) h
    · exact (copy_cross a (fun hh => h (congrArg Sum.inl hh))).trans le_sup_left
    · exact (commutator_comm _ _).trans_le ((commutator_mono le_rfl (copy_le a i)).trans
        ((hk j.val j.property).trans le_sup_right))
    · exact (commutator_mono le_rfl (copy_le a j)).trans ((hk i.val i.property).trans le_sup_right)
    · exact (copy_cross b (fun hh => h (congrArg Sum.inr (Subtype.ext hh)))).trans le_sup_right
  · apply (sup_le cy (iSup_le wle)).antisymm
    let H := C ⊔ ⨆ i, W i
    have hA : der A ≤ H := a.span.ge.trans (sup_le (le_sup_left.trans le_sup_left)
      (iSup_le (fun i => (le_iSup W (.inl i)).trans le_sup_right)))
    exact sup_le hA (sb.cover.le.trans (sup_le (sup_le (le_sup_right.trans le_sup_left) (iSup_le
      (fun i => (le_iSup W (.inr i)).trans le_sup_right))) (sb.shared.trans hA)))

end HeinekenWitness.Copies
