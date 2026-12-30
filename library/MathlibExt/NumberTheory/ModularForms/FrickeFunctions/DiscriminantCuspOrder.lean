/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_isZeroAtImInfty_mul_disc_iff_qExpansion_coeff_le.lean`
and
`P2M/Sol/S_WLight_isZeroAtImInfty_mul_disc_iff_qExpansion_coeff_le.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.QExpansionHelpers

/-!
# Vanishing at the cusp after multiplying by the discriminant

This file reads off vanishing at the cusp of `F Δ` from the q-expansion of `F Δ ^ M`.

## Main statement

* `ModularForm.isZeroAtImInfty_mul_disc_iff_qExpansion_coeff_le`
-/
namespace FrickeFunctions.DiscriminantCuspOrder

noncomputable section

open UpperHalfPlane
open scoped Manifold

open FrickeFunctions.QExpansionHelpers in
/-- Let `F` be holomorphic and `N`-periodic with `F Δ ^ M` bounded at `i∞`, `1 ≤ M`. Then `F Δ`
vanishes at `i∞` if and only if the width-`N` q-coefficients of `F Δ ^ M` of index at most `N
(M - 1)` vanish. -/
public theorem _root_.ModularForm.isZeroAtImInfty_mul_disc_iff_qExpansion_coeff_le (N : ℕ) [NeZero
    N] {F : ℍ → ℂ} {M : ℕ}
    (hM : 1 ≤ M) (hFhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hFper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) N)
    (hFbd : IsBoundedAtImInfty (F * ModularForm.discriminant ^ M)) :
    IsZeroAtImInfty (F * ModularForm.discriminant) ↔
      ∀ n ≤ N * (M - 1),
        (UpperHalfPlane.qExpansion N (F * ModularForm.discriminant ^ M)).coeff n = 0 := by
  rw [show (ModularForm.discriminant : ℍ → ℂ) = ⇑CuspForm.discriminant from
    CuspForm.coe_discriminant.symm]
  have hFbd' : IsBoundedAtImInfty (F * ⇑CuspForm.discriminant ^ M) := by
    rwa [show (⇑CuspForm.discriminant : ℍ → ℂ) = ModularForm.discriminant from
      CuspForm.coe_discriminant]
  exact ⟨qExpansion_coeff_eq_zero_of_isZeroAtImInfty_mul_disc hM hFhol hFper,
    isZeroAtImInfty_mul_disc_of_coeff_le (NeZero.ne N) hM (mdiff_mul_discPow hFhol M)
      (hFper.mul (periodic_discPow_comp_ofComplex M N)) hFbd'⟩

end

end DiscriminantCuspOrder

end FrickeFunctions
