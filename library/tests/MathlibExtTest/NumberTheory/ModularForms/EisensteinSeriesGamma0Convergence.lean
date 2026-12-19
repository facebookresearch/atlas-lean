/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Convergence

open MetaMathlibExt

#check @eisensteinSeriesGamma0_convergence

-- The pairs indexing `E_N(z, s)` at level `5`: `(0, 1)` and `(5, 2)` are among them, `(5, 5)` and
-- `(3, 1)` are not.
example : ((0 : ℤ), (1 : ℤ)) ∈ eisensteinPairs 5 := Set.mem_insert _ _
example : ((5 : ℤ), (2 : ℤ)) ∈ eisensteinPairs 5 :=
  Set.mem_insert_of_mem _ ⟨by norm_num, by norm_num, ⟨1, -2, by norm_num⟩⟩
example : ((5 : ℤ), (5 : ℤ)) ∉ eisensteinPairs 5 := by
  rintro (h | ⟨-, -, h⟩)
  · simp at h
  · exact absurd (Int.isCoprime_iff_gcd_eq_one.1 h) (by norm_num)
example : ((3 : ℤ), (1 : ℤ)) ∉ eisensteinPairs 5 := by
  rintro (h | ⟨-, h, -⟩)
  · simp at h
  · norm_num at h

-- At `z = i`, `s = 2`: `|E_N(i, 2)| ≤ |Z(i, 2)|`.
example (N : ℕ) : ‖eisensteinSeriesGamma0 N Complex.I 2‖ ≤ ‖epsteinSeries Complex.I 2‖ := by
  have h := norm_eisensteinSeriesGamma0_le N (z := Complex.I) (by simp) (s := 2) (by norm_num)
  simp only [Complex.re_ofNat, Complex.ofReal_ofNat] at h
  exact h.1.trans h.2

-- `s ↦ E_N(i, s)` is holomorphic at `s = 2`.
example (N : ℕ) : DifferentiableAt ℂ (eisensteinSeriesGamma0 N Complex.I) 2 :=
  (differentiableOn_eisensteinSeriesGamma0 N (by simp)).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
