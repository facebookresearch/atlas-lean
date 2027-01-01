/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.DFiniteClosure

/-!
# D-finite closure at order zero

A zero factor gives product bound zero. The integral of zero has the prescribed constant
term and order at most one, even when the constant is nonzero.
-/

open PowerSeries

example {K : Type*} [Field K] [CharZero K] {g : K⟦X⟧} (hg : IsDFinite g) (c : K) :
    let F : K⟦X⟧ := MvPowerSeries.pIntegral () 0 (C c)
    IsDFiniteOfOrder (0 * g) 0 ∧ constantCoeff F = c ∧ d⁄dX F = 0 ∧ IsDFiniteOfOrder F 1 := by
  have h₀ : IsDFiniteOfOrder (0 : K⟦X⟧) 0 := ⟨fun _ => 1, one_ne_zero, by simp⟩
  have hz : IsDFinite (0 : K⟦X⟧) := ⟨0, h₀⟩
  have hr := Nat.eq_zero_of_le_zero ((isLeast_finrank_span_iterate_derivative hz).2 h₀)
  have h := hz.closure hg hr rfl
  intro F
  refine ⟨by simpa only [Nat.zero_mul] using h.2.1, ?_, h.2.2.2 c⟩
  change MvPowerSeries.coeff 0 (MvPowerSeries.pIntegral () 0 (MvPowerSeries.C c)) = c
  simp
