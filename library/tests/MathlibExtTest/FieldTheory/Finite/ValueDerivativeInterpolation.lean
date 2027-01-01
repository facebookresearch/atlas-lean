/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.ValueDerivativeInterpolation
import Mathlib.Algebra.Field.ZMod

/-! Independent values and first derivatives in characteristics two and three. -/

open Polynomial

/-- A polynomial of degree below four can vanish at both field elements and have different
slopes there. -/
example : ∃ h : (ZMod 2)[X], h.degree < 4 ∧ (∀ a, h.eval a = 0) ∧
    h.derivative.eval 0 = 1 ∧ h.derivative.eval 1 = 0 := by
  obtain ⟨h, hd, he⟩ := ValueSlope.tables (K := ZMod 2) (fun _ ↦ 0) (fun a ↦ 1 - a)
  exact ⟨h, by simpa [ZMod.card] using hd, fun a ↦ (he a).1, by simpa using (he 0).2,
    by simpa using (he 1).2⟩

/-- Over the field of three elements, the identity table admits constant slope `-1`. -/
example : ∃ h : (ZMod 3)[X], h.degree < 6 ∧ ∀ a, h.eval a = a ∧ h.derivative.eval a = -1 := by
  obtain ⟨h, hd, he⟩ := ValueSlope.tables (K := ZMod 3) id (fun _ ↦ -1)
  exact ⟨h, by simpa [ZMod.card] using hd, he⟩
