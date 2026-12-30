/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsUnitWindow

/-!
These examples check the unit-window bound for `k = 1`, `a = 1` and for `k ≥ 1`, `a = 0` with a
nonzero coefficient at some `n ≥ 2`, and show that the empty strip `E₂ = E₁` has count zero for
arbitrary `k` and `a`.
-/

open Filter Asymptotics MetaMathlibExt

example (F : SelbergClassFunction) (E₂ E₁ : ℝ) :
    (fun T : ℝ ↦ (F.aPointCount 1 1 E₂ E₁ (T + 1) : ℝ) - F.aPointCount 1 1 E₂ E₁ T)
      =O[atTop] Real.log :=
  F.aPointCount_unit_window 1 le_rfl 1 (Or.inl one_ne_zero) E₂ E₁

example (F : SelbergClassFunction) (k n : ℕ) (hn : 2 ≤ n) (ha : F.coeff n ≠ 0) (E₂ E₁ : ℝ) :
    (fun T : ℝ ↦ (F.aPointCount (k + 1) 0 E₂ E₁ (T + 1) : ℝ) - F.aPointCount (k + 1) 0 E₂ E₁ T)
      =O[atTop] Real.log :=
  F.aPointCount_unit_window (k + 1) (by omega) 0 (Or.inr ⟨n, hn, ha⟩) E₂ E₁

example (F : SelbergClassFunction) (k : ℕ) (a : ℂ) (E T : ℝ) :
    F.aPointCount k a E E T = 0 := by
  unfold SelbergClassFunction.aPointCount
  have hempty : {z : ℂ | E < z.re ∧ z.re < E ∧ 0 < z.im ∧ z.im < T ∧
      iteratedDeriv k F.toFun z = a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h₁, h₂, _⟩ ↦ (lt_asymm h₁ h₂)
  rw [hempty, finsum_mem_empty]
