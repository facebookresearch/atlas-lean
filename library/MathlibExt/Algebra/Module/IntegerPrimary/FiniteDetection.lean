/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.FiniteSupports
public import MathlibExt.Algebra.Module.IntegerPrimary.Quotients

/-!
# Exact finite detection by original integer primary restrictions

Original product annihilation earns exhaustive finite primary support. An actual
coefficient map is therefore zero precisely when every original primary restriction
is zero. This uses the native support supremum and original subtype maps, rather
than a supplied faithful family or a comparison-isomorphism outcome.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Submodule

universe u v w z

variable (R : Type u) [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {ι : Type z} [DecidableEq ι] (S : Finset ι) (p : ι → ℤ)

/-- Exhaustive original finite primary restrictions detect a zero coefficient map. -/
theorem integerPrimary_finite_map_zero_iff
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hM : ∀ x : M, (∏ i ∈ S, p i) • x = 0) (u : M →ₗ[R] N) :
    u = 0 ↔ ∀ i ∈ S, integerPrimaryOverRingMap R (p i) u = 0 := by
  constructor
  · intro h i hi
    rw [h]
    ext x
    rfl
  · intro h
    have hker : (⊤ : Submodule R M) ≤ u.ker := by
      rw [← iSup_integerPrimaryOverRing_eq_top R M S p hp hM]
      refine iSup_le fun i => iSup_le fun hi => ?_
      intro x hx
      exact (integerPrimaryOverRingMap_eq_zero_iff R (p i) u).1 (h i hi) x hx
    ext x
    exact hker (mem_top x)

/-- The same actual coefficient restrictions detect equality of original maps. -/
theorem integerPrimary_finite_map_eq_iff
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hM : ∀ x : M, (∏ i ∈ S, p i) • x = 0) (u v : M →ₗ[R] N) :
    u = v ↔ ∀ i ∈ S, integerPrimaryOverRingMap R (p i) u =
      integerPrimaryOverRingMap R (p i) v := by
  rw [← sub_eq_zero, integerPrimary_finite_map_zero_iff R S p hp hM (u - v)]
  simp only [integerPrimaryOverRingMap_sub, sub_eq_zero]

/-- Original coefficient vanishing on a finite support is a native kernel inclusion. -/
theorem integerPrimary_finite_kernel_iff (u : M →ₗ[R] N) :
    (⨆ i ∈ S, integerPrimaryOverRing R M (p i)) ≤ u.ker ↔
      ∀ i ∈ S, integerPrimaryOverRingMap R (p i) u = 0 := by
  simp only [iSup_le_iff, integerPrimaryOverRingMap_eq_zero_iff]
  rfl

end Submodule
