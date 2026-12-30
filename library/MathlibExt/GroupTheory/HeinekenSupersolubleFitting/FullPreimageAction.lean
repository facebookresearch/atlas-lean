/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SecondScalar

/-!
# The automorphisms induced from a full preimage
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement

private theorem fixed_mod_center_of_word {D : Type*} [Group D] (a : MulAut D) (x : D)
    {n : ℕ} (hs : ∀ y, diffWord x y = (y ^ 11) ^ n) :
    (QuotientGroup.mk' (center D)) (a x) = (QuotientGroup.mk' (center D)) x := by
  have he (y : D) : diffWord (a x) y = diffWord x y := by
    rw [hs y]
    simpa only [diffWord, map_inv, map_mul, map_pow,
      MulEquiv.apply_symm_apply] using congrArg a (hs (a.symm y))
  have hz : a x * x⁻¹ ∈ center D := by
    apply mem_center_iff.mpr
    intro y
    have hm := congrArg (fun v => a x * v * y * x⁻¹) (he y⁻¹)
    simpa only [diffWord, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      mul_inv_cancel, mul_one] using hm
  have hh := (QuotientGroup.eq_one_iff (a x * x⁻¹)).mpr hz
  change QuotientGroup.mk' (center D) (a x * x⁻¹) = 1 at hh
  rwa [map_mul, map_inv, mul_inv_eq_one] at hh

/-- Every automorphism of a full preimage abstractly of the form `P × C` fixes its second
center modulo its center, provided the central complement `C` is elementary abelian of exponent 11.
This statement does not assert this for arbitrary automorphisms of the quotient. -/
theorem full_preimage_fixes {D C : Type*} [Group D] [CommGroup C] (e : D ≃* P × C)
    (hc : ∀ c : C, c ^ 11 = 1) (a : MulAut D) (x : D) (hx : x ∈ upperCentralSeries D 2) :
    QuotientGroup.mk' (center D) (a x) = QuotientGroup.mk' (center D) x := by
  rw [← comap_upperCentralSeries e] at hx
  have h₂ : (e x).1 ∈ upperCentralSeries P 2 := by
    apply mem_upperCentralSeries_succ_iff.mpr
    intro p
    have hh := mem_upperCentralSeries_succ_iff.mp hx (p, (1 : C))
    rw [upperCentralSeries_one, Subgroup.center_prod] at hh
    rw [upperCentralSeries_one]
    exact hh.1
  obtain ⟨n, hn⟩ := scalar_second (e x).1 h₂
  apply fixed_mod_center_of_word a x (n := n)
  intro y
  apply e.injective
  rw [show e (diffWord x y) = diffWord (e x) (e y) from hom_diffWord e.toMonoidHom x y,
    map_pow, map_pow]
  apply Prod.ext (hn (e y).1)
  change ((e y).2 * (e x).2)⁻¹ * ((e x).2 * (e y).2) = ((e y).2 ^ 11) ^ n
  rw [mul_comm (e x).2 (e y).2, inv_mul_cancel, hc, one_pow]

end HeinekenWitness.Key
