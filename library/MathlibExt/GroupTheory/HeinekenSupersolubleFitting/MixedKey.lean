/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.AllSecondAction

/-!
# The second center and mixed centralization inside the ambient normal product
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
variable {G L : Type*} [Group G] [Group L]

private theorem map_second (f : G →* L) (hf : Function.Injective f) (H : Subgroup G) :
    (secondInside H).map f = secondInside (H.map f) := by
  let e := H.equivMapOfInjective f hf
  have hU : (upperCentralSeries H 2).map e.toMonoidHom = upperCentralSeries (H.map f) 2 := by
    rw [← comap_upperCentralSeries e]
    exact map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective _
  change ((upperCentralSeries H 2).map H.subtype).map f =
    (upperCentralSeries _ 2).map (H.map f).subtype
  rw [← hU, Subgroup.map_map, Subgroup.map_map]; rfl

/-- After constructing the plus parts and the shared part with these properties, the mixed center
centralization follows for key groups without an assumption about the action on the other's
center. -/
theorem key_mixed_conditional (A B : Subgroup G) [B.Normal] (hk : Member B)
    (S V M Q : Subgroup G) (hA : (R A).map A.subtype = S ⊔ M) (hB : (R B).map B.subtype = V ⊔ M)
    (hSV : ⁅S, V⁆ ≤ innerCenter ((R B).map B.subtype)) (hMV :
      ⁅M, V⁆ ≤ innerCenter ((R B).map B.subtype))
    (hSM : ⁅S, M⁆ ≤ innerCenter ((R A).map A.subtype)) (hQS :
      ⁅Q, S⁆ ≤ innerCenter ((R A).map A.subtype))
    (hQB : Q ≤ B) (hgen : ⁅M, Q⁆ = M) : ⁅(R A).map A.subtype,
      innerCenter ((R B).map B.subtype)⁆ = ⊥ := by
  let I := B.subtype
  have hI : (⊤ : Subgroup B).map I = B := (Subgroup.map_top _).trans B.range_subtype
  have hact := map_mono (f := I) (key_second_action hk)
  rw [Subgroup.map_commutator, map_second I B.subtype_injective, hI] at hact
  change _ ≤ (innerCenter (R B)).map I at hact
  rw [map_inside I B.subtype_injective] at hact
  have hmA : M ≤ (R A).map A.subtype := hA ▸ le_sup_right
  have hmix := plus_moved hB hSV hMV hSM hQS hmA ((commutator_mono le_rfl hQB).trans hact) hgen
  have hZ := map_mono (f := I) (derived_center_le_second hk)
  change (innerCenter (R B)).map I ≤ ⁅R B, R B⁆.map I at hZ
  rw [map_inside I B.subtype_injective, Subgroup.map_commutator] at hZ
  exact centralization_tail hA hB hSV hmix hZ

end HeinekenWitness.Key
