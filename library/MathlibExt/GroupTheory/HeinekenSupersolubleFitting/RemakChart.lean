/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakFixed
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.AllSecondAction
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# A concrete array of quotient factors and lifts for a key group's derived quotient
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Subgroup hiding commutator
open Key
open scoped commutatorElement
variable {G : Type*} [Group G]
/-- The center of the derived group is normal in the ambient group. -/
instance normalBase : (J G).Normal := by unfold J innerCenter; infer_instance
/-- The ambient group modulo the center of its derived subgroup. -/
abbrev base (G : Type*) [Group G] := G ⧸ J G
/-- The quotient map from the ambient group to `base G`. -/
abbrev pr := QuotientGroup.mk' (J G)

private theorem single_block {D W U : Subgroup G} (hD : D = W ⊔ U) (hd : D ≤ Key.R G) (hu : U ≤ J G)
    (hw : Nonempty (W ≃* P)) (ha : innerCenter D ⊓ ⁅D, D⁆ ≤ J G) :
    ∃ (f : PQ →* base G) (l : P →* G), Function.Injective f ∧ f.range = D.map pr ∧
      Function.Injective l ∧ l.range ≤ D ∧ ∀ p, f (toPQ p) = pr (l p) := by
  let e := hw.some.symm
  let l := W.subtype.comp e.toMonoidHom
  have wl : W ≤ D := hD ▸ le_sup_left
  have hl : l.range = W := by rw [MonoidHom.range_comp, show e.toMonoidHom.range = ⊤ from
    MonoidHom.range_eq_top.mpr e.surjective, Subgroup.map_top, range_subtype]
  have hi := W.subtype_injective.comp e.injective
  have hcen := local_center hD hd hu hw ha
  have hjk : (pr.comp l).ker = center P := by
    ext p
    change (↑(l p) : G ⧸ J G) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hp
      apply mem_center_iff.mpr
      intro v; apply hi
      change l (v * p) = l (p * v)
      rw [map_mul, map_mul]
      exact mem_centralizer_iff.mp hp.2 (l v) (hd (wl (hl ▸ (show l v ∈ l.range from ⟨v, rfl⟩))))
    · intro hp
      have hw' : l p ∈ W := hl ▸ (show l p ∈ l.range from ⟨p, rfl⟩)
      refine hcen ⟨wl hw', ?_⟩
      apply mem_centralizer_iff.mpr
      intro d dmem
      obtain ⟨w, wmem, u, umem, rfl⟩ := decompose_join
        (fun w h u h' => mem_centralizer_iff.mp (hu h').2 w (hd (wl h)) : Commuting W U) (hD ▸ dmem)
      obtain ⟨x, rfl⟩ := (show w ∈ l.range from hl.symm ▸ wmem)
      have comm : Commute x p := mem_center_iff.mp hp x
      exact ((Commute.map comm l).mul_left
        ((mem_centralizer_iff.mp (hu umem).2 (l p) (hd (wl hw'))).symm : Commute u (l p))).eq
  let f := QuotientGroup.lift (center P) (pr.comp l) hjk.ge
  have hf : Function.Injective f := (QuotientGroup.injective_lift_iff _ _ _).mpr hjk.symm
  have hr : f.range = (pr.comp l).range := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective _ y; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨toPQ p, rfl⟩
  have hzero : U.map pr = ⊥ := (Subgroup.map_eq_bot_iff _).mpr (hu.trans
    (QuotientGroup.ker_mk' _).ge)
  exact ⟨f, l, hf, by rw [hr, MonoidHom.range_comp, hl, hD, Subgroup.map_sup,
    hzero, sup_bot_eq], hi, hl.trans_le wl, fun _ => rfl⟩

private def split (n : ℕ) : V (Fin (n + 1)) ≃* PQ × V (Fin n) where
  toFun x := (x 0, fun i => x i.succ)
  invFun v := Fin.cases v.1 v.2
  left_inv _x := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Coordinates retain a copy of the original `P` above each quotient axis. -/
structure Chart (Y : Subgroup G) where
  /-- The number of quotient factors in the chart. -/
  n : ℕ
  /-- The coordinate embedding in the ambient quotient. -/
  f : V (Fin n) →* base G
  /-- Distinct coordinate vectors have distinct images. -/
  inj : Function.Injective f
  /-- The coordinates parametrize exactly the image of the given subgroup. -/
  image : f.range = Y.map pr
  /-- A homomorphism from `P` lifting each coordinate factor. -/
  lift : Fin n → P →* G
  /-- Each lifted homomorphism embeds `P` faithfully. -/
  inj_lift : ∀ i, Function.Injective (lift i)
  /-- Every lifted copy lies in the specified subgroup. -/
  le_lift : ∀ i, (lift i).range ≤ Y
  /-- Reduction of the lift to the central quotient is the corresponding coordinate embedding. -/
  lift_axis : ∀ i p, f (embed i (toPQ p)) = pr (lift i p)

private theorem disj {D Y : Subgroup G} (h : D ⊓ Y = J G) : Disjoint (D.map pr) (Y.map pr) := by
  rw [disjoint_iff_inf_le]; rintro _ ⟨⟨d, hd, rfl⟩, ⟨y, hy, he⟩⟩
  have hc : d ∈ (Y.map pr).comap pr := ⟨y, hy, he⟩
  have hker : pr.ker ≤ Y := (QuotientGroup.ker_mk' _).le.trans (h.symm.trans_le inf_le_right)
  rw [comap_map_eq_self hker] at hc
  exact (QuotientGroup.eq_one_iff _).mpr (show d ∈ J G from h ▸ (show d ∈ D ⊓ Y from ⟨hd, hc⟩))

private theorem split_zero {n : ℕ} (p : PQ) : split n (embed 0 p) = (p, 1) := by
  apply Prod.ext
  · change Pi.mulSingle (M := fun _ : Fin (n + 1) => PQ) 0 p 0 = p
    rw [Pi.mulSingle_eq_same]
  · funext j; exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin (n + 1) => PQ) j.succ_ne_zero p

private theorem split_next {n : ℕ} (i : Fin n) (p : PQ) :
    split n (embed i.succ p) = (1, embed i p) := by
  apply Prod.ext
  · exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin (n + 1) => PQ) i.succ_ne_zero.symm p
  · funext j
    change Pi.mulSingle (M := fun _ : Fin (n + 1) => PQ) i.succ p j.succ = Pi.mulSingle (M :=
      fun _ : Fin n => PQ) i p j
    by_cases h : j = i
    · subst j; simp
    · rw [Pi.mulSingle_eq_of_ne (fun hh => h (Fin.succ_injective _ hh)), Pi.mulSingle_eq_of_ne h]

private theorem charts {Y C : Subgroup G} (h : Factors G Y C) :
    Y ≤ Key.R G ∧ (innerCenter Y ⊓ ⁅Y, Y⁆ ≤ J G → Nonempty (Chart Y)) := by
  induction h with
  | start =>
    refine ⟨inf_le_left, fun _ => ⟨⟨0, 1, Function.injective_of_subsingleton _, ?_,
      Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
    simp [QuotientGroup.map_mk'_self, pr]
  | @append Y C D W U _ _ _ hd hw hu hD _ hint hDY _ ih =>
    obtain ⟨hy, hiy⟩ := ih
    refine ⟨sup_le hd hy, fun ha => ?_⟩
    obtain ⟨c⟩ := hiy (subanchor (sup_comm D Y ▸ ha) hy ((commutator_comm Y D).trans_le hDY))
    obtain ⟨f, l, hf, hr, il, leD, hl⟩ := single_block hD hd hu hw (subanchor ha hd hDY)
    have hc : ⁅D.map pr, Y.map pr⁆ = ⊥ := by
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact hDY
    have comm (p : PQ) (z : V (Fin c.n)) : Commute (f p) (c.f z) := (commuting_iff.mpr hc) _
      (hr ▸ (show f p ∈ f.range from ⟨p, rfl⟩)) _ (c.image ▸ (show c.f z ∈ c.f.range from ⟨z, rfl⟩))
    let F := (f.noncommCoprod c.f comm).comp (split c.n).toMonoidHom
    have hinj := ((MonoidHom.noncommCoprod_injective f c.f comm).mpr ⟨hf, c.inj,
      by rw [hr, c.image]; exact disj hint⟩).comp (split _).injective
    refine ⟨⟨c.n + 1, F, hinj, ?_, Fin.cases l c.lift, Fin.cases il c.inj_lift,
      Fin.cases (leD.trans le_sup_left) (fun i => (c.le_lift i).trans le_sup_right), ?_⟩⟩
    · rw [MonoidHom.range_comp, show (split c.n).toMonoidHom.range =
        ⊤ from MonoidHom.range_eq_top.mpr (split _).surjective,
        Subgroup.map_top, MonoidHom.noncommCoprod_range, hr, c.image, Subgroup.map_sup]
    · refine Fin.cases (fun p => ?_) (fun i p => ?_)
      · change (f.noncommCoprod c.f comm) (split _ (embed 0 (toPQ p))) = pr (l p)
        rw [split_zero, MonoidHom.noncommCoprod_apply, map_one, mul_one, hl]
      · change (f.noncommCoprod c.f comm) (split _ (embed i.succ (toPQ p))) = pr (c.lift i p)
        rw [split_next, MonoidHom.noncommCoprod_apply, map_one, one_mul, c.lift_axis]

/-- The decomposition of a key group gives coordinates on its derived central quotient and a lift
of each axis. -/
theorem key_chart (h : Member G) : Nonempty (Chart (Key.R G)) := (charts h.factors).2 inf_le_left

end HeinekenWitness.Remak
