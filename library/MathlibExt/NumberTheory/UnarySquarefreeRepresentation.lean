/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The unary Aubry–Davenport–Cassels property

For a reduced fraction representing a ring element by $aX^2$, the square of its denominator
divides $a$. Conversely a nonunit square divisor immediately supplies a missing value.

## References

* P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Example 2.5, p. 7,
  <https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>.
-/

namespace MathlibExt.NumberTheory

open IsFractionRing

/-- **The unary ADC criterion.**
Over a unique factorization domain, let $a\ne0$. Every ring element represented by $aX^2$
over the fraction field is already represented over the ring if and only if $a$ is squarefree.

Source: P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Example 2.5, p. 7,
<https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>. The proof using a reduced denominator
also works in characteristic two, as derived here. -/
public theorem unary_adc_iff_squarefree {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {a : R} (ha : a ≠ 0) :
    (∀ s : R, (∃ x : K, algebraMap R K a * x ^ 2 = algebraMap R K s) →
      ∃ y : R, a * y ^ 2 = s) ↔ Squarefree a := by
  let φ := algebraMap R K
  have hφ := IsFractionRing.injective R K
  constructor
  · intro H b hb; obtain ⟨k,hk⟩ := hb
    have hb₀ : b ≠ 0 := by intro h; simp [h] at hk; contradiction
    have hk₀ : k ≠ 0 := by intro h; simp [h] at hk; contradiction
    have hbK : φ b ≠ 0 := (map_ne_zero_iff φ hφ).mpr hb₀
    obtain ⟨y,hy⟩ := H k ⟨(φ b)⁻¹, by
      change φ a * _ = φ k; rw [hk, map_mul, map_mul]; field_simp⟩
    have he : k * (b * (b * y^2)) = k * 1 := by rw [hk] at hy; linear_combination hy
    exact isUnit_of_dvd_one ⟨b*y^2, (mul_left_cancel₀ hk₀ he).symm⟩
  · rintro hs s ⟨x,hx⟩
    let u := num R x
    let v : R := den R x
    have hv : φ v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den R x).prop
    have he : a*u^2 = s*v^2 := by
      apply hφ; change φ _ = φ _
      rw [map_mul, map_mul, map_pow, map_pow]
      have hmul : x * φ v = φ u := (num_mul_den_eq_num_iff_eq (A := R)).mpr rfl
      rw [← hmul, mul_pow, ← mul_assoc, hx]
    have hdiv : v^2 ∣ a*u^2 := ⟨s, by rw [he, mul_comm]⟩
    have hc : IsRelPrime (v^2) (u^2) := (num_den_reduced R x).symm.pow_left.pow_right
    have hu := hs v (by simpa only [sq] using hc.dvd_of_dvd_mul_right hdiv)
    obtain ⟨y,hy⟩ := (isUnit_den_iff x).mp hu
    exact ⟨y, hφ (by simp only [map_mul,map_pow,hy]; exact hx)⟩

end MathlibExt.NumberTheory
