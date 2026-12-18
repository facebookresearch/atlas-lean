/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.StripUnfolding
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open UpperHalfPlane MeasureTheory ModularGroup
open scoped MatrixGroups

#check @tiling_strip
#check @lintegral_gammaFundamentalSet_tsum_eq_strip

-- `Γ₀(N)` contains `Γ∞`, so the tiling applies to it.
example (N : ℕ) : GammaInf ≤ CongruenceSubgroup.Gamma0 N := fun g hg => by
  rw [CongruenceSubgroup.Gamma0_mem] at hg ⊢
  change (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at hg
  simp [hg]

-- For the full group, `Γ∞ \ SL(2, ℤ)` indexes the translates, and the union of the translates of
-- the fundamental set is a fundamental domain for the translations.
example : IsFundamentalDomain (Subgroup.zpowers T)
    (translatesOfFundamentalSet (⊤ : Subgroup SL(2, ℤ))) volume :=
  isFundamentalDomain_translatesOfFundamentalSet le_top
