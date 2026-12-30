/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ProductDerived

/-!
# Quotient coordinates on the derived group in the ambient group
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- Pull a coordinate subgroup back along `f` and view it in the ambient group. -/
abbrev pre {X : Type*} [Group X] (S : Subgroup G) (f : S →* X) (L : Subgroup X) :=
    (L.comap f).map S.subtype

/-- Coordinates on the derived central quotient give a surjection from the embedded derived group,
with central kernel and the specified full axis preimages. -/
theorem quotient_coords (A : Subgroup G) {n : ℕ} (F : V (Fin n) ≃* bar A) :
    ∃ f : der A →* V (Fin n), Function.Surjective f ∧ f.ker = center (der A) ∧
    ∀ i, pre (der A) f (axis i) = (full F i).map A.subtype := by
  let e := (Key.R A).equivMapOfInjective A.subtype A.subtype_injective
  let p := pr.subgroupMap (Key.R A)
  let f := F.symm.toMonoidHom.comp (p.comp e.symm.toMonoidHom)
  refine ⟨f, F.symm.surjective.comp ((pr.subgroupMap_surjective _).comp e.symm.surjective), ?_, ?_⟩
  · ext v
    have hk : v ∈ f.ker ↔ (e.symm v).val ∈ J A := by
      change F.symm (p (e.symm v)) = 1 ↔ _
      rw [map_eq_one_iff _ F.symm.injective]
      exact (Subtype.ext_iff.trans (show pr (e.symm v).val = 1 ↔ _ from QuotientGroup.eq_one_iff _))
    rw [hk]; change (e.symm v).val ∈ innerCenter (Key.R A) ↔ v ∈ center (der A)
    have hmem : (e.symm v).val ∈ innerCenter (Key.R A) ↔ e.symm v ∈ center (Key.R A) := by
      constructor
      · intro h; exact mem_center_iff.mpr fun w =>
          Subtype.ext (mem_centralizer_iff.mp h.2 _ w.property)
      · intro h; exact ⟨(e.symm v).property, mem_centralizer_iff.mpr fun y hy =>
          congrArg Subtype.val (mem_center_iff.mp h ⟨y, hy⟩)⟩
    rw [hmem]; exact (mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm.trans
      (by change e (e.symm v) ∈ (center (Key.R A)).map e.toMonoidHom ↔ _
          rw [show (center (Key.R A)).map e.toMonoidHom = center (der A) from map_center_eq e,
            e.apply_symm_apply])
  · intro i; ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(e.symm v).val, ⟨p (e.symm v), ⟨f v, hv, F.apply_symm_apply _⟩, rfl⟩,
        congrArg Subtype.val (e.apply_symm_apply v)⟩
    · rintro ⟨x, hx, rfl⟩
      let v : Key.R A := ⟨x, Orbit.full_le F i hx⟩
      refine ⟨e v, ?_, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := hx
      change F.symm (p (e.symm (e v))) ∈ axis i
      rw [e.symm_apply_apply, show p v = F u from Subtype.ext he.symm, F.symm_apply_apply]; exact hu

/-- For a surjection with kernel the center, the full preimage of the target center is the second
center. -/
theorem second_pre {X : Type*} [Group X] (S : Subgroup G) (f : S →* X) (hf : Function.Surjective f)
    (hk : f.ker = center S) : pre S f (center X) = secondInside S := by
  apply congrArg (Subgroup.map S.subtype); ext x
  change f x ∈ center X ↔ x ∈ upperCentralSeries S 2
  rw [mem_upperCentralSeries_succ_iff, upperCentralSeries_one, mem_center_iff]
  constructor
  · intro hc y; rw [← hk]; change f ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]; exact (hc (f y)).symm
  · intro h y; obtain ⟨y, rfl⟩ :=
      hf y; apply Eq.symm; apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]; exact (hk.ge (h y) : ⁅x, y⁆ ∈ f.ker)

end HeinekenWitness.Copies
