/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.KadisonSingerPureStateExtension

/-!
# Checks for the Kadison–Singer extension theorem
-/

open MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted

example (i : ℕ) : basisVec i i = 1 := lp.single_apply_self ..

example (φ : (Ell2 →L[ℂ] Ell2) → ℂ) (hφ : IsPureDiagonalState φ) :
    ∃! ψ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ T, IsDiagonal T → ψ T = φ T := by
  obtain ⟨ψ, hs, he, hu⟩ := pureStateUniqueExtension_holds φ hφ
  exact ⟨ψ, ⟨hs, he⟩, fun ψ' h => hu ψ' h.1 h.2⟩
