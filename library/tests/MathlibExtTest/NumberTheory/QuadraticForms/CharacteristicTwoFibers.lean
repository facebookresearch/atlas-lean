/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.CharacteristicTwoFibers

-- For a binary-dimensional space with such a direction, every level has exactly q points.
example {F V : Type*} [Field F] [Finite F] [CharP F 2] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Q : QuadraticForm F V) {u : V} (hu : Q u ≠ 0)
    (hr : ∀ x, Q.polarBilin x u = 0) (h : Module.finrank F V = 2) :
    Nat.card {x : V // Q x = 0} = Nat.card F := by
  simpa using FiniteField.quadratic_fibers_of_regular_radical Q hu hr (n := 1) h 0
