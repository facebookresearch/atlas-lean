/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.AdoIwasawa
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Algebra.Field.ZMod

/-!
# Faithful actions of matrix Lie algebras

In both characteristics the identity matrix is nonzero and central: detecting it tests more
than the adjoint representation alone can establish.
-/

open MathlibExt.GroupTheory.AdoIwasawaWanted.RepresentationTheory.AdoIwasawa

attribute [local instance 100] LieRing.ofAssociativeRing

example : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : FiniteDimensional ℚ V)
    (ρ : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V), ρ 1 ≠ 0 := by
  obtain ⟨V, hV, mV, fV, ρ, hρ⟩ := adoIwasawa (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ)
  exact ⟨V, hV, mV, fV, ρ, fun h => one_ne_zero (hρ (h.trans (map_zero ρ).symm))⟩

example : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
    (_ : FiniteDimensional (ZMod 2) V)
    (ρ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ⁅ZMod 2⁆ Module.End (ZMod 2) V), ρ 1 ≠ 0 := by
  obtain ⟨V, hV, mV, fV, ρ, hρ⟩ :=
    adoIwasawa (K := ZMod 2) (L := Matrix (Fin 2) (Fin 2) (ZMod 2))
  exact ⟨V, hV, mV, fV, ρ, fun h => one_ne_zero (hρ (h.trans (map_zero ρ).symm))⟩
