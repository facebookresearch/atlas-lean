/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakMonomial
public import Mathlib.GroupTheory.Commutator.Finite

/-!
# The group of central shears of the finite direct power has exponent eleven
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key (PQ)
open Subgroup hiding commutator
variable {ι : Type*} [Finite ι]

/-- Automorphisms inducing the identity in every coordinate modulo the center of `PQ`. -/
def shears (ι : Type*) : Subgroup (MulAut (V ι)) where
  carrier := {e | ∀ x i, factorCenterProjection (e x i) = factorCenterProjection (x i)}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb := fun x i => (ha (b x) i).trans (hb x i)
  inv_mem' {a} ha := fun x i => (ha (a.symm x) i).symm.trans (by rw [a.apply_symm_apply])

private theorem stem_power : center (V ι) ≤ _root_.commutator (V ι) := by
  rw [Subgroup.center_pi, commutator_def, ← pi_top (f := fun _ : ι => PQ) Set.univ,
    commutator_pi_pi_of_finite]
  intro x hx i hi; exact center_le_derived (hx i hi)

private def twist (a : shears ι) : V ι →* center (V ι) := by
  have hz (x : V ι) : x⁻¹ * a.val x ∈ center (V ι) := by
    rw [Subgroup.center_pi]
    intro i _
    apply (QuotientGroup.eq_one_iff _).mp
    change factorCenterProjection ((x i)⁻¹ * (a.val x i)) = 1
    rw [map_mul, map_inv, a.property x i, inv_mul_cancel]
  refine {toFun := fun x => ⟨_, hz x⟩, map_one' := Subtype.ext (by simp), map_mul' := ?_}
  intro x y
  apply Subtype.ext
  change (x * y)⁻¹ * a.val (x * y) = (x⁻¹ * a.val x) * (y⁻¹ * a.val y)
  calc
    _ = y⁻¹ * (x⁻¹ * a.val x) * a.val y := by rw [map_mul, mul_inv_rev]; simp only [mul_assoc]
    _ = _ := by rw [mem_center_iff.mp (hz x) y⁻¹, mul_assoc]

/-- Raising any central shear of a finite direct power to the eleventh power gives the identity.
-/
theorem shear_power (a : shears ι) : a ^ 11 = 1 := by
  let d := twist a
  have hfixed (z : center (V ι)) : a.val z.val = z.val := by
    have hd := Group.Abelianization.commutator_le_ker d (stem_power z.property)
    have he : z.val⁻¹ * a.val z.val = 1 := congrArg Subtype.val (show d z.val = 1 from hd)
    exact inv_mul_eq_one.mp he |>.symm
  have hp (x : V ι) (n : ℕ) : (a.val ^ n) x = x * ((d x).val) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' a.val, MulAut.mul_apply, ih, map_mul, map_pow, hfixed (d x)]
      rw [show a.val x = x * (d x).val by change a.val x = x * (x⁻¹ * a.val x); simp,
        pow_succ' (d x).val, mul_assoc]
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have he : (d x).val ^ 11 = 1 := funext fun i => center_exp ((d x).val i)
  rw [Subgroup.coe_pow]
  exact (hp x 11).trans (by rw [he, mul_one]; rfl)

/-- The central shears of a finite direct power form an eleven-group. -/
theorem shear_pgroup : IsPGroup 11 (shears ι) := fun x => ⟨1, by rw [pow_one, shear_power]⟩

end HeinekenWitness.Remak
