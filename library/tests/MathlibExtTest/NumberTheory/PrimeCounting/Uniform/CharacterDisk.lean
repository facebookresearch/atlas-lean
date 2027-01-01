/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.CharacterDisk

open DirichletCharacter Complex
open scoped ComplexConjugate

#print axioms DirichletCharacter.logDeriv_three_four_one
#print axioms DirichletCharacter.exists_diskBound_regularL
#print axioms DirichletCharacter.LFunction_conj_of_sq_eq_one

example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ ≠ 1) (hχ : χ ^ 2 = 1) {s : ℂ} (hs : 0 < s.re) (hz : χ.LFunction s = 0) :
    χ.LFunction (conj s) = 0 := by
  rw [LFunction_conj_of_sq_eq_one hc hχ hs, hz, map_zero]

example {σ : ℝ} (hs : 1 < σ) : (logDeriv riemannZeta σ).re ≤ 0 := by
  have h := logDeriv_three_four_one (1 : DirichletCharacter ℂ 1) hs 0
  simp only [LFunction_modOne_eq, ofReal_zero, mul_zero, zero_mul, add_zero] at h
  linarith
