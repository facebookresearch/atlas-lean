/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaloisHullAndCoreOfConjugateBiquadraticOrders

open MetaMathlibExt NumberField Polynomial

example : Irreducible (X ^ 4 + 36 * X + 63 : ℚ[X]) := by
  have H := (conjugate_biquadratic_quartic_power_orders.2.2.2.2.2.2 0).1
  rw [← H]
  exact minpoly.irreducible (RingOfIntegers.isIntegral_coe _).tower_top

example : ∃ S₁ S₂ T : Subalgebra ℤ (𝓞 (CyclotomicField 24 ℚ)),
    S₁.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup = 6 ∧
    S₂.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup = 5400 ∧ S₁ ≠ S₂ := by
  have H := galois_hull_and_core_biquadratic_quartic_orders
  have distinct {A B T : Subalgebra ℤ (𝓞 (CyclotomicField 24 ℚ))}
      (hA : A.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup = 6)
      (hB : B.toSubmodule.toAddSubgroup.relIndex T.toSubmodule.toAddSubgroup = 5400) : A ≠ B := by
    rintro rfl
    exact (by decide : (6 : ℕ) ≠ 5400) (hA.symm.trans hB)
  exact ⟨_, _, _, H.2.2.1, H.2.2.2.1, distinct H.2.2.1 H.2.2.2.1⟩
