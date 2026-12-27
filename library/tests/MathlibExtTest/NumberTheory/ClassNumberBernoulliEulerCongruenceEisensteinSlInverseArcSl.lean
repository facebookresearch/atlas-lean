/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinSlInverseArcSl

/-!
# Endpoint and interior tests for the real Eisenstein inverse

The tests take `p = ArcSl(1)` and periods `p` and `p · exp(2πi/3)`, with `x ∈ [0, p]` for
argument recovery.
-/

namespace MathlibExtTest.NumberTheory.EisensteinSlInverse

open MetaMathlibExt

private noncomputable abbrev arc (t : ℝ) := ∫ s in (0 : ℝ)..t, (1 - s ^ 3) ^ (-(2 / 3) : ℝ)

private noncomputable abbrev sl (L : PeriodPair) (p x : ℝ) : ℂ :=
  6 * L.weierstrassP (p * (x / (-3 * p))) / (9 + L.derivWeierstrassP (p * (x / (-3 * p))))

variable (L : PeriodPair) (p : ℝ) (hp : p = arc 1) (h₁ : L.ω₁ = p)
  (h₂ : L.ω₂ = p * Complex.exp (2 * Real.pi * Complex.I / 3))

-- At the singular integration endpoint, the integrated series still sums to the period.
example : HasSum (fun n : ℕ => (-1) ^ n * (Ring.choose (-2 / 3 : ℚ) n : ℝ) / (3 * n + 1)) p := by
  have h := (eisensteinSl_inverse_arcSl L p hp h₁ h₂).1 1 ⟨zero_le_one, le_rfl⟩
  simpa only [hp, arc, one_pow, mul_one] using h

-- Both closed endpoints are included, even though the Weierstrass function has a pole at zero.
example : sl L p 0 = 0 ∧ sl L p p = 1 := by
  have h := (eisensteinSl_inverse_arcSl L p hp h₁ h₂).2.2
  have hzero : sl L p (arc 0) = (0 : ℝ) := (h 0 ⟨le_rfl, zero_le_one⟩).2
  have hone : sl L p (arc 1) = (1 : ℝ) := (h 1 ⟨zero_le_one, le_rfl⟩).2
  rw [show arc 0 = 0 by simp [arc], Complex.ofReal_zero] at hzero
  exact ⟨hzero, by rwa [← hp, Complex.ofReal_one] at hone⟩

-- Reading off the real part of Sl supplies the argument that ArcSl inverts.
example {x : ℝ} (hx : x ∈ Set.Icc 0 p) : arc (sl L p x).re = x := by
  obtain ⟨s, _, he, h⟩ := (eisensteinSl_inverse_arcSl L p hp h₁ h₂).2.1 x hx
  change sl L p x = (s : ℂ) at he
  simpa only [he, Complex.ofReal_re] using (show arc s = x from h)

end MathlibExtTest.NumberTheory.EisensteinSlInverse
