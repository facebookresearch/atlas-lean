/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Maps
public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Original finite power kernels exhaust native integer primary support

Each original scalar-power kernel maps into the native primary component.
These kernels increase under original exponent refinement, and their supremum
is exactly the primary support with its original ring-linear structure. This
is a finite-witness description of actual elements, not a supplied stability
or boundedness outcome.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- Each original scalar-power linear kernel lies in native primary support. -/
theorem integerPrimaryStage_le (p : ℤ) (r : ℕ) :
    (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker ≤ integerPrimaryOverRing R M p := by
  intro x hx
  apply (integerPrimaryOverRing_mem_iff R M p x).2
  exact ⟨r, hx⟩

/-- The original scalar-power kernel has the native primary inclusion. -/
def integerPrimaryStageInclusion (p : ℤ) (r : ℕ) :
    (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker →ₗ[R] integerPrimaryOverRing R M p :=
  inclusion (integerPrimaryStage_le R M p r)

/-- The native primary inclusion retains the original finite-stage representative. -/
@[simp] theorem integerPrimaryStageInclusion_apply (p : ℤ) (r : ℕ)
    (x : (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker) :
    (integerPrimaryStageInclusion R M p r x : M) = x := rfl

/-- The original subtype characteristic is unchanged by passage to primary support. -/
theorem integerPrimaryStageInclusion_subtype (p : ℤ) (r : ℕ) :
    (integerPrimaryOverRing R M p).subtype.comp (integerPrimaryStageInclusion R M p r) =
      (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker.subtype := rfl

/-- Original exponent refinement increases the actual scalar-power kernels. -/
theorem integerPrimaryStage_mono (p : ℤ) {r s : ℕ} (h : r ≤ s) :
    (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker ≤
      (p ^ s • (LinearMap.id : M →ₗ[R] M)).ker := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  change p ^ r • x = 0 at hx
  change p ^ (r + t) • x = 0
  rw [pow_add, mul_comm (p ^ r) (p ^ t), mul_smul, hx, smul_zero]

/-- The actual primary support is the supremum of its original finite power kernels. -/
theorem integerPrimaryOverRing_eq_iSup_kernel (p : ℤ) :
    integerPrimaryOverRing R M p = ⨆ r : ℕ, (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
    exact mem_iSup_of_mem r hr
  · exact iSup_le (fun r => integerPrimaryStage_le R M p r)

/-- The original exponent-zero stage is the actual zero kernel. -/
theorem integerPrimaryStage_zero (p : ℤ) :
    (p ^ (0 : ℕ) • (LinearMap.id : M →ₗ[R] M)).ker = ⊥ := by
  simp

/-- Every primary element comes from an actual original finite-stage kernel. -/
theorem integerPrimaryOverRing_exists_stage (p : ℤ) (x : integerPrimaryOverRing R M p) :
    ∃ r : ℕ, ∃ y : (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker,
      integerPrimaryStageInclusion R M p r y = x := by
  obtain ⟨r, hr⟩ := integerPrimaryOverRing_exists_power R M p x
  exact ⟨r, ⟨x, hr⟩, rfl⟩

/-- Vanishing on original primary support is equivalent to vanishing on every finite-stage
kernel. -/
theorem integerPrimaryOverRingMap_zero_iff_stages {N : Type*} [AddCommGroup N] [Module R N]
    (p : ℤ) (u : M →ₗ[R] N) :
    integerPrimaryOverRingMap R p u = 0 ↔
      ∀ r : ℕ, ∀ x : (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker, u (x : M) = 0 := by
  rw [integerPrimaryOverRingMap_eq_zero_iff]
  constructor
  · intro h r x
    exact h x (integerPrimaryStage_le R M p r x.property)
  · intro h x hx
    obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
    exact h r ⟨x, hr⟩

end Submodule
