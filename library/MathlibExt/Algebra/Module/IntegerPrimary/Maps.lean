/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.OverRing
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Original ring-linear maps on native integer primary support

Every original ring-linear map preserves integer power annihilation. Restriction
to the native primary carrier therefore remains linear over the original ring.
The actual subtype characteristic, identity, ordered composition and additive
coefficient laws are retained; no kernel preservation by a second functor is used.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v w z

variable (R : Type u) [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type z} [AddCommGroup P] [Module R P]

/-- An original ring-linear map preserves the native integer primary carrier. -/
theorem integerPrimaryOverRing_map_mem (p : ℤ) (u : M →ₗ[R] N) (x : M)
    (hx : x ∈ integerPrimaryOverRing R M p) : u x ∈ integerPrimaryOverRing R N p := by
  obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
  apply (integerPrimaryOverRing_mem_iff R N p (u x)).2
  refine ⟨r, ?_⟩
  rw [← u.toAddMonoidHom.map_zsmul (p ^ r) x, hr, map_zero]

/-- The original coefficient map restricts linearly over its original ring. -/
def integerPrimaryOverRingMap (p : ℤ) (u : M →ₗ[R] N) :
    integerPrimaryOverRing R M p →ₗ[R] integerPrimaryOverRing R N p :=
  (u.domRestrict (integerPrimaryOverRing R M p)).codRestrict
    (integerPrimaryOverRing R N p)
    (fun x => integerPrimaryOverRing_map_mem R p u x x.property)

/-- The restricted primary map has its original coefficient value. -/
@[simp] theorem integerPrimaryOverRingMap_apply (p : ℤ) (u : M →ₗ[R] N)
    (x : integerPrimaryOverRing R M p) :
    (integerPrimaryOverRingMap R p u x : N) = u (x : M) := rfl

/-- The native subtype characteristic retains the original coefficient map. -/
theorem integerPrimaryOverRingMap_subtype (p : ℤ) (u : M →ₗ[R] N) :
    (integerPrimaryOverRing R N p).subtype.comp (integerPrimaryOverRingMap R p u) =
      u.comp (integerPrimaryOverRing R M p).subtype := rfl

/-- The original identity restricts identically to primary support. -/
@[simp] theorem integerPrimaryOverRingMap_id (p : ℤ) :
    integerPrimaryOverRingMap R p (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x
  rfl

/-- Original coefficient composition keeps its actual order after restriction. -/
@[simp] theorem integerPrimaryOverRingMap_comp (p : ℤ) (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    integerPrimaryOverRingMap R p (v.comp u) =
      (integerPrimaryOverRingMap R p v).comp (integerPrimaryOverRingMap R p u) := by
  ext x
  rfl

/-- Original coefficient addition restricts additively. -/
@[simp] theorem integerPrimaryOverRingMap_add (p : ℤ) (u v : M →ₗ[R] N) :
    integerPrimaryOverRingMap R p (u + v) =
      integerPrimaryOverRingMap R p u + integerPrimaryOverRingMap R p v := by
  ext x
  rfl

/-- Original integer coefficients restrict with their actual scalar. -/
@[simp] theorem integerPrimaryOverRingMap_zsmul (p : ℤ) (u : M →ₗ[R] N) (n : ℤ) :
    integerPrimaryOverRingMap R p (n • u) = n • integerPrimaryOverRingMap R p u := by
  ext x
  rfl

/-- Original coefficient negation restricts with its actual additive inverse. -/
@[simp] theorem integerPrimaryOverRingMap_neg (p : ℤ) (u : M →ₗ[R] N) :
    integerPrimaryOverRingMap R p (-u) = -integerPrimaryOverRingMap R p u := by
  ext x
  rfl

/-- Original coefficient subtraction restricts with its actual difference. -/
@[simp] theorem integerPrimaryOverRingMap_sub (p : ℤ) (u v : M →ₗ[R] N) :
    integerPrimaryOverRingMap R p (u - v) =
      integerPrimaryOverRingMap R p u - integerPrimaryOverRingMap R p v := by
  ext x
  rfl

/-- Restriction to integer scalars agrees with the existing native primary-component map. -/
theorem integerPrimaryOverRingMap_native_value (p : ℤ) (u : M →ₗ[R] N)
    (x : integerPrimaryOverRing R M p) :
    (integerPrimaryOverRingMap R p u x : N) =
      (Ideal.primaryComponent.map (Ideal.span ({p} : Set ℤ)) (u.restrictScalars ℤ)
        ⟨x, x.property⟩ : N) := rfl

/-- The restricted coefficient map vanishes exactly on its original primary carrier. -/
theorem integerPrimaryOverRingMap_eq_zero_iff (p : ℤ) (u : M →ₗ[R] N) :
    integerPrimaryOverRingMap R p u = 0 ↔ ∀ x ∈ integerPrimaryOverRing R M p, u x = 0 := by
  constructor
  · intro h x hx
    have H := LinearMap.congr_fun h ⟨x, hx⟩
    exact congrArg Subtype.val H
  · intro h
    ext x
    exact h x x.property

end Submodule
