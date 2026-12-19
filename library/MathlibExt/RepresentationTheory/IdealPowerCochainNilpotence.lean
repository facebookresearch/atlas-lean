/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainMultiplication

/-!
# Nilpotence bounds for filtered coefficient cochain products

A zero ideal power makes each later ideal-power coefficient zero. Consequently,
all components of a filtered cochain product vanish when its output ideal degree
reaches that power. The bound concerns ideal degree and holds in every pair of
cochain degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory
open Representation.StableIdealPowerProducts

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The representation on a zero ideal power is a zero object. -/
theorem powerCoefficient_isZero {N a : ℕ} (hN : I ^ N = ⊥) (ha : N ≤ a) :
    Limits.IsZero (powerCoefficient k α I hI a) := by
  apply (Limits.IsZero.iff_id_eq_zero).mpr
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : (x : R) ∈ I ^ a := x.property
  rw [power_zero_of_le I hN ha] at hx
  exact Submodule.mem_bot.mp hx

/-- The coefficient multiplication vanishes at an output ideal degree beyond nilpotence. -/
theorem powerMultiplication_zero {N a b : ℕ} (hN : I ^ N = ⊥) (hab : N ≤ a + b) :
    powerMultiplication k G α I hI a b = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : (powerProduct k I a b x : R) ∈ I ^ (a + b) :=
    (powerProduct k I a b x).property
  rw [power_zero_of_le I hN hab] at hx
  exact Submodule.mem_bot.mp hx

/-- Every cochain component of the product vanishes at the same ideal-degree bound. -/
theorem powerPairing_zero {N a b : ℕ} (hN : I ^ N = ⊥) (hab : N ≤ a + b) (p q : ℕ) :
    (powerPairing k G α I hI a b).pair p q = 0 := by
  rw [powerPairing_pair, powerMultiplication_zero k G α I hI hN hab,
    Functor.map_zero, HomologicalComplex.zero_f, Limits.comp_zero]

end groupCohomology.IdealPowerFiltration
