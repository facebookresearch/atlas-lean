/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectAction

/-!
# The central line of each block is precisely its subgroup of eleventh powers
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
open scoped IsMulCommutative
variable {G : Type*} [Group G]
private abbrev nth : P →* C where
  toFun x := Multiplicative.ofAdd (red x.t)
  map_one' := rfl
  map_mul' x y := by change red (product x y).t = red x.t + red y.t; simp [product]

/-- Both the order and the intrinsic power description of a block's central line. -/
theorem line_power {D U : Subgroup G} (e : D ≃* P × U) (hu : Elementary U) (hz :
    innerCenter D = J G) :
    Nat.card (lineOf D) = 11 ∧ ∃ p : D →* G, p.range = lineOf D ∧ ∀ d : D, p d = d.val ^ 11 := by
  have instAbU : IsMulCommutative U :=
    ⟨⟨fun x y => Subtype.ext (hu.1 _ x.property _ y.property).eq⟩⟩
  let inc := e.symm.toMonoidHom.comp (MonoidHom.inl P U)
  let l := (D.subtype.comp inc).comp lineP
  let f := nth.comp ((MonoidHom.fst P U).comp e.toMonoidHom)
  have il : Function.Injective l :=
    fun x y h => Multiplicative.toAdd.injective (central_inj (congrArg P.t
    (congrArg Prod.fst (e.symm.injective (Subtype.ext h : inc (lineP x) = inc (lineP y))))))
  have hf : Function.Surjective f := by
    intro t; obtain ⟨s, hs⟩ := ZMod.castHom_surjective (by decide : 11 ∣ 121) t.toAdd
    refine ⟨e.symm (⟨0, 0, 0, s⟩, 1), ?_⟩
    apply Multiplicative.toAdd.injective; change red (e (e.symm _)).1.t = _
    rw [e.apply_symm_apply]; exact hs
  have hl : l.range = lineOf D := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hzP : lineP z ∈ _root_.commutator P := by
        rw [← ab_kernel]; change Multiplicative.ofAdd (0, red (central z.toAdd)) = (1 :
          Multiplicative (F × F)); rw [red_central]; rfl
      refine ⟨?_, hz ▸ (show l z ∈ innerCenter D from ⟨(inc (lineP z)).property, ?_⟩)⟩
      · exact (map_commutator_eq (D.subtype.comp inc)).le.trans (commutator_mono
          ((MonoidHom.range_comp _ _).le.trans (map_subtype_le _))
            ((MonoidHom.range_comp _ _).le.trans (map_subtype_le _)))
          (mem_map_of_mem _ hzP)
      · apply mem_centralizer_iff.mpr
        intro x hx; let v : D := ⟨x, hx⟩
        change D.subtype (v * inc (lineP z)) = D.subtype (inc (lineP z) * v)
        apply congrArg D.subtype (e.injective _)
        rw [map_mul, map_mul]; change e v * e (e.symm (lineP z, 1)) = e (e.symm (lineP z, 1)) * e v
        rw [e.apply_symm_apply]; exact Prod.ext (zP_comm z.toAdd _) (by simp)
    · rintro x ⟨hv, hz'⟩
      rw [← map_subtype_commutator] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      rw [← hz] at hz'
      have he : e v ∈ center (P × U) := (map_center_eq e) ▸ mem_map_of_mem e.toMonoidHom
        (mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp hz'.2 y.val y.property))
      rw [Subgroup.center_prod] at he
      have hline := he.1; rw [center_P] at hline; obtain ⟨t, ht⟩ := hline
      have hu' : (e v).2 = 1 := Group.Abelianization.commutator_le_ker
        ((MonoidHom.snd P U).comp e.toMonoidHom) hv
      refine ⟨t, congrArg D.subtype (e.injective ?_)⟩
      change e (e.symm (lineP t, 1)) = e v; rw [e.apply_symm_apply]; exact Prod.ext ht hu'.symm
  refine ⟨by rw [← hl, ← Nat.card_congr
    (MonoidHom.ofInjective il).toEquiv]; change Nat.card (ZMod 11) = 11; simp,
    l.comp f, by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, Subgroup.map_top, hl], ?_⟩
  intro d
  change D.subtype (inc (lineP (f d))) = D.subtype (d ^ 11)
  apply congrArg D.subtype (e.injective _)
  change e (e.symm (lineP (f d), 1)) = e (d ^ 11)
  rw [e.apply_symm_apply, map_pow]; exact Prod.ext (eleventh_power _).symm
    (Subtype.ext (hu.2 _ (e d).2.property)).symm

end HeinekenWitness.Select
