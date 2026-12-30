/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs

import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Abel

/-!
# Group extensions from two-cocycles

`TwistedExtension.build` uses the same coordinates for every cocycle. In particular, the
coordinate section `q ↦ (0, q)` need not take the identity to the identity.
-/

namespace TwistedExtension

open Multiplicative groupCohomology

variable {A Q : Type*} [AddCommGroup A] [Group Q] [DistribMulAction Q A]

/-- Let a group `Q` act by automorphisms on an additive abelian group `A`. For any two-cocycle
`c`, not necessarily normalized, the product `(a, q) * (b, r) = (a + q • b + c q r, q * r)`
makes `A × Q` a group with identity `(u, 1)`, where `u = -c 1 1`. The inclusion
`a ↦ (a + u, 1)` and second projection give an extension of `Q` by `A` in which conjugation by
any lift of `q` acts on `A` as `q` does.

Source: [C. Löh, *Group Cohomology* (summer semester 2019, §1.5.2, proof of Theorem 1.5.10,
pp. 36–37, group structure, extension and action on the
kernel)][loeh2019groupcohomology] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (GroupExtension, GroupExtension.inl_conjAct_comm,
groupCohomology.map_one_fst_of_isCocycle₂ and
groupCohomology.map_one_snd_of_isCocycle₂)][mathlib-v4-36-0]. -/
public theorem build (c : Q → Q → A)
    (hc : ∀ x y z, c x y + c (x * y) z = x • c y z + c x (y * z)) :
    let u := -c 1 1
    ∃ g : Group (A × Q), letI := g
      (1 : A × Q) = (u, 1) ∧
      (∀ x y : A × Q, x * y = (x.1 + x.2 • y.1 + c x.2 y.2, x.2 * y.2)) ∧
      ∃ E : GroupExtension (Multiplicative A) (A × Q) Q,
        (∀ a, E.inl (ofAdd a) = (a + u, 1)) ∧ (∀ x, E.rightHom x = x.2) ∧
        ∀ x a, E.conjAct x (ofAdd a) = ofAdd (x.2 • a) := by
  intro u
  have h : IsCocycle₂ (Function.uncurry c) := fun x y z ↦ (add_comm _ _).trans (hc x y z)
  have h₁ (q : Q) : c 1 q = c 1 1 := map_one_fst_of_isCocycle₂ h q
  have h₂ (q : Q) : c q 1 = q • c 1 1 := map_one_snd_of_isCocycle₂ h q
  let g : Group (A × Q) := {
    one := (u, 1)
    mul := fun x y ↦ (x.1 + x.2 • y.1 + c x.2 y.2, x.2 * y.2)
    inv := fun x ↦ (u - x.2⁻¹ • x.1 - c x.2⁻¹ x.2, x.2⁻¹)
    one_mul := by
      rintro ⟨a, q⟩
      change (u + (1 : Q) • a + c 1 q, 1 * q) = (a, q)
      rw [h₁, one_mul, one_smul, add_comm u, add_assoc, neg_add_cancel, add_zero]
    mul_one := by
      rintro ⟨a, q⟩
      change (a + q • u + c q 1, q * 1) = (a, q)
      rw [h₂, mul_one, smul_neg, neg_add_cancel_right]
    mul_assoc := by
      rintro ⟨a, q⟩ ⟨b, r⟩ ⟨d, s⟩
      change (a + q • b + c q r + (q * r) • d + c (q * r) s, q * r * s) =
        (a + q • (b + r • d + c r s) + c q (r * s), q * (r * s))
      rw [mul_assoc, mul_smul, smul_add, smul_add, eq_sub_of_add_eq (hc q r s)]
      congr 1
      abel
    inv_mul_cancel := by
      rintro ⟨a, q⟩
      change (u - q⁻¹ • a - c q⁻¹ q + q⁻¹ • a + c q⁻¹ q, q⁻¹ * q) = (u, 1)
      rw [inv_mul_cancel]
      congr 1
      abel }
  let _ := g
  have mul (x y : A × Q) : x * y = (x.1 + x.2 • y.1 + c x.2 y.2, x.2 * y.2) := rfl
  let i : Multiplicative A →* A × Q := {
    toFun := fun a ↦ (a.toAdd + u, 1)
    map_one' := by
      change ((0 : A) + u, (1 : Q)) = (u, 1)
      rw [zero_add]
    map_mul' := by
      intro a b
      rw [mul]
      simp [u]
      abel }
  let p : A × Q →* Q := {
    toFun := Prod.snd
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have hi : Function.Injective i := fun _ _ e ↦
    Multiplicative.toAdd.injective (add_right_cancel (congrArg Prod.fst e))
  have hexact : i.range = p.ker := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · exact fun hx ↦ ⟨ofAdd (x.1 - u), Prod.ext (sub_add_cancel _ _) hx.symm⟩
  let E : GroupExtension (Multiplicative A) (A × Q) Q :=
    ⟨i, p, hi, hexact, fun q ↦ ⟨(0, q), rfl⟩⟩
  refine ⟨g, rfl, mul, E, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro x a
  apply E.inl_injective
  rw [E.inl_conjAct_comm, mul_inv_eq_iff_eq_mul, mul, mul]
  change (x.1 + x.2 • (a + u) + c x.2 1, x.2 * 1) =
    (x.2 • a + u + (1 : Q) • x.1 + c 1 x.2, 1 * x.2)
  rw [h₁ x.2, h₂ x.2, one_mul, mul_one, one_smul, smul_add, smul_neg]
  unfold u
  congr 1
  abel

end TwistedExtension
