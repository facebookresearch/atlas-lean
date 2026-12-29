/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NilElementsLocallyNilpotentRadicalKourovka2Problem64
import Mathlib.GroupTheory.Perm.Basic

/-! # Tests for nil-elements and the locally nilpotent radical -/

open MathlibExt.GroupTheory.NilElementsLocallyNilpotentRadicalKourovka2Problem64Wanted

example : ¬ nilElementsEqualLocallyNilpotentRadical :=
  nilElementsEqualLocallyNilpotentRadical_refuted

example {G : Type} [CommGroup G] (g : G) : IsNilElement g := by
  intro x
  exact ⟨1, by simp [mul_comm]⟩

-- A transposition in S₃ fixes a nonidentity three-cycle under the commutator map.
example : ¬ IsNilElement (Equiv.swap (0 : Fin 3) 1) := by
  let g := Equiv.swap (0 : Fin 3) 1
  let x := g * Equiv.swap 1 2
  have hx : x ≠ 1 := by decide +revert
  have he : x⁻¹ * g⁻¹ * x * g = x := by decide +revert
  intro h
  obtain ⟨n, hn⟩ := h x
  exact hx ((Function.iterate_fixed (f := fun y => y⁻¹ * g⁻¹ * y * g) he n).symm.trans hn)
