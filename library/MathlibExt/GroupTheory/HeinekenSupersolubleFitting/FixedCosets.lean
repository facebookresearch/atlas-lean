/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterAction

/-!
# Fixed representatives of central cosets modulo the power subgroup
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit
open Subgroup hiding commutator
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G] [Finite G]
private instance fact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance fact11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- If a five-group acts trivially on an elementary eleven-subgroup modulo a normal subgroup `L`
contained in it, its fixed points together with `L` generate that eleven-subgroup. -/
theorem fixed_representatives {C L Q : Subgroup G} [L.Normal] (hL : L ≤ C) (el : Elementary C)
    (hc : ⁅Q, C⁆ ≤ L) (hq : IsPGroup 5 Q) : C ≤ (C ⊓ centralizer (Q : Set G)) ⊔ L := by
  let f := QuotientGroup.mk' L
  let act : MulAction Q G := MulAction.compHom G (MulAut.conj.comp Q.subtype)
  intro x hx
  have delta {y : G} (he : f y = f x) : x⁻¹ * y ∈ L := (QuotientGroup.eq_one_iff _).mp (by
    change f (x⁻¹ * y) = 1; rw [map_mul, map_inv, he, inv_mul_cancel])
  have memC {y : G} (he : f y = f x) : y ∈ C := by
    simpa only [mul_inv_cancel_left] using C.mul_mem hx (hL (delta he))
  let X : SubMulAction Q G := {
    carrier := {y | f y = f x}
    smul_mem' := fun g y hy => by
      change f (MulAut.conj g.val y) = f x
      have hd : f ((MulAut.conj g.val y) * y⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hc (commutator_mem_commutator g.property (memC hy)))
      rw [map_mul, map_inv, mul_inv_eq_one] at hd; exact hd.trans hy }
  let e : L ≃ X := {
    toFun := fun l => ⟨x * l.val, by change f (x * l.val) = f x; rw [map_mul,
      show f l.val = 1 from (QuotientGroup.eq_one_iff _).mpr l.property, mul_one]⟩
    invFun := fun y => ⟨x⁻¹ * y.val, delta y.property⟩
    left_inv := fun l => Subtype.ext (inv_mul_cancel_left _ _)
    right_inv := fun y => Subtype.ext (mul_inv_cancel_left _ _) }
  have hpow : IsPGroup 11 L := fun l => ⟨1, Subtype.ext (el.2 _ (hL l.property))⟩
  obtain ⟨n, hn⟩ := hpow.exists_card_eq
  have nd : ¬5 ∣ Nat.card X := by
    rw [← Nat.card_congr e, hn]
    intro h
    exact (by decide : ¬5 ∣ 11) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  obtain ⟨v, hv⟩ := hq.nonempty_fixed_point_of_prime_not_dvd_card X nd
  have vfixed : v.val ∈ centralizer (Q : Set G) := mem_centralizer_iff.mpr fun g hg =>
    mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hv (⟨g, hg⟩ : Q)))
  have hl' : v.val⁻¹ * x ∈ L := (QuotientGroup.eq_one_iff _).mp
    (by change f (_ * _) = 1; rw [map_mul, map_inv, show f v.val = f x from v.property,
      inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using ((C ⊓ centralizer (Q : Set G)) ⊔ L).mul_mem
    ((show C ⊓ centralizer (Q : Set G) ≤ _ from le_sup_left) ⟨memC v.property,
      vfixed⟩) ((show L ≤ _ from le_sup_right) hl')

end HeinekenWitness.Copies
