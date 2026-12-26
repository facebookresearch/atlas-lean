/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticOrbitDenominators
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

#print axioms MathlibExt.NumberTheory.elliptic_orbit_denominators

open UpperHalfPlane MathlibExt.NumberTheory
open scoped MatrixGroups

-- An integer translate of ρ, with denominator 1.
example (z : ℍ) (hz : (z : ℂ) = 1 + ρ) : ∃ g : SL(2, ℤ), z = g • ρ :=
  (elliptic_orbit_denominators z).2.2 ⟨1, 1, by norm_num, by norm_num, by rw [hz]; push_cast; ring⟩

-- (1 + i)/2 lies in the orbit of i, as 2 divides 1² + 1.
example (z : ℍ) (hz : (z : ℂ) = (1 + Complex.I) / 2) : ∃ g : SL(2, ℤ), z = g • (.I : ℍ) :=
  (elliptic_orbit_denominators z).1.2
    ⟨1, 2, by norm_num, by norm_num, by rw [hz, coe_I]; push_cast; ring⟩

-- (2 + ρ)/3 lies in the orbit of ρ: 3 divides 2² - 2 + 1 = 3 (though not 2² + 2 + 1 = 7).
example (z : ℍ) (hz : (z : ℂ) = (2 + ρ) / 3) : ∃ g : SL(2, ℤ), z = g • ρ :=
  (elliptic_orbit_denominators z).2.2 ⟨2, 3, by norm_num, by norm_num, by rw [hz]; push_cast; ring⟩

-- i/2 is not in the orbit of i: the real and imaginary parts force a = 0 and c = 2, and 2 ∤ 1.
example (z : ℍ) (hz : (z : ℂ) = Complex.I / 2) : ¬ ∃ g : SL(2, ℤ), z = g • (.I : ℍ) := by
  intro hg
  obtain ⟨a, c, hc, hd, h⟩ := (elliptic_orbit_denominators z).1.1 hg
  rw [hz, coe_I, div_eq_div_iff (by norm_num) (by exact_mod_cast hc.ne')] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have hc2 : c = 2 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  subst hre hc2
  norm_num at hd

-- ρ/2 is not in the orbit of ρ: the real and imaginary parts force a = 0 and c = 2, and 2 ∤ 1.
example (z : ℍ) (hz : (z : ℂ) = ρ / 2) : ¬ ∃ g : SL(2, ℤ), z = g • ρ := by
  intro hg
  obtain ⟨a, c, hc, hd, h⟩ := (elliptic_orbit_denominators z).2.1 hg
  rw [hz, div_eq_div_iff (by norm_num) (by exact_mod_cast hc.ne')] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [ρ] at hre him
  have hc2 : c = 2 := by
    have h3 : (0 : ℝ) < √3 := by positivity
    have h' : √3 * ((c : ℝ) - 2) = 0 := by linarith
    have : (c : ℝ) = 2 := by
      rcases mul_eq_zero.1 h' with h | h
      · linarith
      · linarith
    exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  subst hc2
  have ha : a = 0 := by
    have : (a : ℝ) = 0 := by norm_num at hre; linarith
    exact_mod_cast this
  subst ha
  norm_num at hd
