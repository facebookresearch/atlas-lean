/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakFullPreimages

/-!
# A Sylow-invariant family in a normal key subgroup of an ambient finite group
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- Conjugation by an ambient group element, restricted to the normal subgroup `A`. -/
abbrev quoConj (A : Subgroup G) [A.Normal] (g : G) := MulAut.conjNormal (H := A) g
private instance charJ {T : Type*} [Group T] : (J T).Characteristic := by
    unfold J innerCenter; infer_instance

private def quotAct (A : Subgroup G) [A.Normal] : G →* MulAut (base A) where
  toFun g := QuotientGroup.congr (J A) (J A) (quoConj A g)
    (characteristic_iff_map_eq.mp inferInstance _)
  map_one' := MulEquiv.ext (fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (J A) x
    change pr ((MulAut.conjNormal (H := A) 1) y) = pr y; rw [map_one]; rfl)
  map_mul' g h := MulEquiv.ext (fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (J A) x
    change pr ((MulAut.conjNormal (H := A) (g * h)) y) = pr (quoConj A g (quoConj A h y))
    rw [map_mul]; rfl)

private theorem bar_derived (T : Type*) [Group T] : bar T = Key.R (base T) :=
  map_commutator_of_surjective (QuotientGroup.mk'_surjective _)
private instance barChar (T : Type*) [Group T] : (bar T).Characteristic :=
  (bar_derived T).symm ▸ inferInstance

private def act (A : Subgroup G) [A.Normal] : G →* MulAut (bar A) :=
    (MulAut.characteristic (bar A)).comp (quotAct A)

/-- The full preimage in the key group of a single axis in the chosen quotient coordinates. -/
abbrev full {T : Type*} [Group T] {n : ℕ} (F : V (Fin n) ≃* bar T) (i : Fin n) : Subgroup T :=
  (((axis i).map F.toMonoidHom).map (bar T).subtype).comap pr

/-- The full preimages in `A` are permuted by conjugation by the actual Sylow subgroup of the
ambient group. No individually invariant family or existing decomposition is assumed as input. -/
theorem sylow_full_preimages (A : Subgroup G) [A.Normal] (h : Member A) (Q : Sylow 5 G) :
    ∃ (n : ℕ) (F : V (Fin n) ≃* bar A), (∀ i : Fin n, ∃ W U : Subgroup A,
      Nonempty (W ≃* P) ∧ U ≤ J A ∧ W ⊔ U = full F i ∧ Disjoint W U ∧
      Nonempty (full F i ≃* W × U)) ∧ ∀ g :
        Q, ∀ i, ∃ j, (full F i).map (quoConj A g.val).toMonoidHom = full F j := by
  let ρ := (act A).comp Q.toSubgroup.subtype
  obtain ⟨n, F, l, hs⟩ := key_full_preimages h Q.isPGroup ρ
  refine ⟨n, F, l, fun g i => ?_⟩
  obtain ⟨j, hj⟩ := hs g i
  refine ⟨j, ?_⟩
  let T (k : Fin n) := (axis k).map F.toMonoidHom
  change (T i).map (ρ g).toMonoidHom = T j at hj
  have point (x : A) (k : Fin n) : x ∈ full F k ↔ ∃ v ∈ T k, (v : base A) = pr x := Iff.rfl
  have transport (x : A) : quoConj A g.val x ∈ full F j ↔ x ∈ full F i := by
    rw [point, point]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨w, hw, hvw⟩ := (show v ∈ (T i).map (ρ g).toMonoidHom from hj.symm ▸ hv)
      refine ⟨w, hw, (quotAct A g.val).injective ?_⟩
      exact (congrArg Subtype.val hvw).trans he
    · rintro ⟨v, hv, he⟩
      exact ⟨ρ g v, hj ▸ (show ρ g v ∈ (T i).map (ρ g).toMonoidHom from ⟨v, hv, rfl⟩),
        congrArg (quotAct A g.val) he⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (transport y).mpr hy
  · intro hx; obtain ⟨y, rfl⟩ := (quoConj A g.val).surjective x
    exact ⟨y, (transport y).mp hx, rfl⟩

end HeinekenWitness.Remak
