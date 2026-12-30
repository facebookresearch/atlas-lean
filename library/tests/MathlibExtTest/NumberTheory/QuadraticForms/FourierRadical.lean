/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.FourierRadical

open Classical in
example {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Fintype V]
    (Q : QuadraticForm F V) (L : V →ₗ[F] F) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (r : LinearMap.ker Q.polarBilin) (hr : ψ (Q r.val + L r.val) ≠ 1) :
    ∑ x : V, ψ (Q x + L x) = 0 := by
  have H := FiniteField.quadratic_fourier_normSq Q L ψ hψ
  dsimp only at H
  rw [ite_eq_right (fun h ↦ hr (h r))] at H
  exact Complex.normSq_eq_zero.mp H
