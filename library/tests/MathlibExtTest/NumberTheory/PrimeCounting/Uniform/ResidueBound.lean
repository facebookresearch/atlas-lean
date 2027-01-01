/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.ResidueBound

open DirichletCharacter Metric Filter
open scoped Topology ComplexOrder

#print axioms DirichletCharacter.residue_bound_of_zero

-- The first-order bound at the outer allowed zero.
example {F G : ℂ → ℂ} {M : ℝ} (hg : Differentiable ℂ G) (hf : AnalyticAt ℂ F (9 / 8))
    (he : G =ᶠ[𝓝 (9 / 8 : ℂ)] fun s ↦ (s - 1) * F s)
    (hw : F (9 / 8) = 1) (ha : ∀ k, 0 ≤ (-1 : ℂ) ^ k * iteratedDeriv k F (9 / 8))
    (hm : 0 ≤ M) (hb : ∀ s ∈ sphere (9 / 8 : ℂ) (1 / 2), ‖G s‖ ≤ M)
    (hz : G (7 / 8) = 0) : 1 / 8 ≤ 2 * ‖G 1‖ + 3 * M / 2 := by
  have h := residue_bound_of_zero hg hf he hw ha hm hb
    (d := 1/8) (by norm_num) le_rfl (by norm_num; exact hz) (n := 1) (by decide)
  linarith
#print axioms DirichletCharacter.exists_le_residue_of_zero
