/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Module.NatInt

/-!
# Native integer primary support with the original ring action

The underlying carrier is the native primary component for the principal
integer ideal. Its power-annihilation characterization proves stability under
the original, possibly noncommutative, ring action. This adds the original
ring-linear structure without replacing the native primary-component factory
or assuming torsion, a domain, or a decomposition outcome.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The native principal integer primary component has its original power criterion. -/
theorem integerPrimary_mem_iff (p : ℤ) (x : M) :
    x ∈ Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ)) ↔
      ∃ r : ℕ, p ^ r • x = 0 := by
  rw [Ideal.primaryComponent_mem]
  simp only [Ideal.span_singleton_pow, torsionBySet_span_singleton_eq, mem_torsionBy_iff]

/-- Every original ring coefficient preserves the native integer primary support. -/
theorem integerPrimary_smul_mem (p : ℤ) (a : R) (x : M)
    (hx : x ∈ Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ))) :
    a • x ∈ Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ)) := by
  obtain ⟨r, hr⟩ := (integerPrimary_mem_iff M p x).1 hx
  apply (integerPrimary_mem_iff M p (a • x)).2
  refine ⟨r, ?_⟩
  have H := (DistribSMul.toAddMonoidHom M a).map_zsmul (p ^ r) x
  rw [← H, hr, smul_zero]

/-- The existing native integer primary carrier retains the original ring-module structure. -/
def integerPrimaryOverRing (p : ℤ) : Submodule R M where
  carrier := Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ))
  zero_mem' := (Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ))).zero_mem
  add_mem' := fun hx hy => (Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ))).add_mem hx hy
  smul_mem' := fun a x hx => integerPrimary_smul_mem R M p a x hx

/-- Membership retains the original integer power-annihilation criterion. -/
theorem integerPrimaryOverRing_mem_iff (p : ℤ) (x : M) :
    x ∈ integerPrimaryOverRing R M p ↔ ∃ r : ℕ, p ^ r • x = 0 :=
  integerPrimary_mem_iff M p x

/-- Restriction to integer scalars recovers exactly the native primary component. -/
theorem integerPrimaryOverRing_restrictScalars (p : ℤ) :
    (integerPrimaryOverRing R M p).restrictScalars ℤ =
      Ideal.primaryComponent M (Ideal.span ({p} : Set ℤ)) := by
  ext x
  rfl

/-- The original zero scalar gives the whole module as its native primary support. -/
theorem integerPrimaryOverRing_zero : integerPrimaryOverRing R M 0 = ⊤ := by
  ext x
  simp only [integerPrimaryOverRing_mem_iff, mem_top, iff_true]
  exact ⟨1, by simp⟩

/-- The original unit scalar has zero primary support. -/
theorem integerPrimaryOverRing_one : integerPrimaryOverRing R M 1 = ⊥ := by
  ext x
  simp only [integerPrimaryOverRing_mem_iff, mem_bot]
  constructor
  · rintro ⟨r, h⟩
    simpa only [one_pow, one_zsmul] using h
  · intro h
    exact ⟨0, by simp [h]⟩

/-- A native primary element retains a finite original power-annihilation witness. -/
theorem integerPrimaryOverRing_exists_power (p : ℤ) (x : integerPrimaryOverRing R M p) :
    ∃ r : ℕ, p ^ r • (x : M) = 0 :=
  (integerPrimaryOverRing_mem_iff R M p x).1 x.property

end Submodule
