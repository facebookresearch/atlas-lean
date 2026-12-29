/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumSubsetNMarkoffSpectrumAttained
import MathlibExt.NumberTheory.NLagrangeSqrtTwo
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for attainment in the Markoff spectrum
-/

open MetaMathlibExt

private lemma silver_mem : Real.sqrt 8 ∈ nLagrangeSpectrum 1 :=
  ⟨Real.sqrt 2, irrational_sqrt_two, lagrange_value_sqrt_two⟩

example : Real.sqrt 8 ∈ nMarkoffSpectrum 1 :=
  (nLagrangeSpectrum_subset_nMarkoffSpectrum_attained 1 le_rfl).1 silver_mem

example : ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ x ≠ y ∧
    nMarkoffApproximability 1 x y = Real.sqrt 8 ∧
    ∃ s t : ℤ, (s, t) ≠ 0 ∧
      |x - y| / (|(s : ℝ) - t * x| * |(s : ℝ) - t * y|) = Real.sqrt 8 := by
  obtain ⟨x, y, hx, hy, hxy, hval, s, t, hst, he⟩ :=
    (nLagrangeSpectrum_subset_nMarkoffSpectrum_attained 1 le_rfl).2 _ silver_mem
  refine ⟨x, y, hx, hy, hxy, hval, s, t, hst, ?_⟩
  simpa [Int.gcd_eq_natAbs] using he

-- The same value has a maximizing pair at every positive divisor of the index.
example {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : m ∣ n) {a : ℝ}
    (ha : a ∈ nLagrangeSpectrum n) :
    ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ x ≠ y ∧ nMarkoffApproximability m x y = a ∧
      ∃ s t : ℤ, (s, t) ≠ 0 ∧
        (((Int.gcd t m : ℝ) * |x - y| /
          (|(s : ℝ) - t * x| * |(s : ℝ) - t * y|) : ℝ) : EReal) =
          nMarkoffApproximability m x y := by
  have h := (nSpectrum_subset_of_dvd m n hm hd hn).1.1 ha
  obtain ⟨x, y, hx, hy, hxy, hval, s, t, hst, he⟩ :=
    (nLagrangeSpectrum_subset_nMarkoffSpectrum_attained m hm).2 a h
  exact ⟨x, y, hx, hy, hxy, hval, s, t, hst, he.trans hval.symm⟩
