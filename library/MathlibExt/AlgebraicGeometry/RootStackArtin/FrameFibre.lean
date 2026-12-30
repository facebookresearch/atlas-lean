/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Units

/-!
# Solving the two frame equations

Over a commutative ring, let `c` be a unit and suppose `c.val * τ ^ n = f`. The comparison fibre
is in bijection with the units: each change of frame determines both chart coordinates uniquely.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FrameFibre

variable {A : Type*} [CommRing A] (f τ : A) (n : ℕ) (c : Aˣ)

/-- A unit and a scalar satisfying the framed chart equation. -/
abbrev ChartData := {p : Aˣ × A // p.2 ^ n = p.1.val * f}

/-- A chart point together with a unit satisfying the two isomorphism equations. -/
abbrev Data := Σ p : ChartData f n,
  {z : Aˣ // z.val * p.val.2 = τ ∧ z ^ n * c = p.val.1⁻¹}

/-- For a framed test root the comparison arrow determines both chart coordinates, even
on nonreduced test algebras without any invertibility assumption on the exponent. -/
def equiv (h : c.val * τ ^ n = f) : Data f τ n c ≃ Aˣ where
  toFun v := v.2.val
  invFun z := ⟨⟨((z ^ n * c)⁻¹, z⁻¹.val * τ), by
    rw [← h, mul_pow, mul_inv_rev, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val]
    calc
      _ = (c⁻¹.val * c.val) * ((z⁻¹.val ^ n) * τ ^ n) := by rw [Units.inv_mul, one_mul]
      _ = _ := by ac_rfl⟩, ⟨z, by rw [← mul_assoc, Units.mul_inv, one_mul], by rw [inv_inv]⟩⟩
  left_inv v := by
    obtain ⟨⟨⟨u, t⟩, ht⟩, ⟨z, hz, hp⟩⟩ := v
    change z.val * t = τ at hz
    change z ^ n * c = u⁻¹ at hp
    have h1 : (z ^ n * c)⁻¹ = u := by rw [hp, inv_inv]
    have h2 : z⁻¹.val * τ = t := by rw [← hz, ← mul_assoc, Units.inv_mul, one_mul]
    subst u t
    rfl
  right_inv z := rfl

end FrameFibre
end AlgebraicGeometry.RootStackArtin
