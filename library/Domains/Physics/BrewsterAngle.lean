/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
import Mathlib.Tactic.LinearCombination

/-!
# Brewster's angle and Fresnel reflection

## References

- [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*
  (Vol. I, §33-6; Vol. II, §33-4, Eqs. (33.51), (33.53), (33.55))][feynman2010lectures].
- [L. Lundström, P. Jansson and J. Larsson, *Formulas and theory for SK2300 Optical Physics*
  (Sessions 2 and 5)][lundstrom2014optical].
-/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves Real

namespace WantedExt.Physics

-- Snell's law matches the sine components. Matching the cosine components as well
-- would force the two refractive indices to have the same square.
private lemma s_numerator_ne {n₁ n₂ θ₁ θ₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hne : n₁ ≠ n₂) (hsnell : snell n₁ n₂ θ₁ θ₂) : n₁ * cos θ₁ ≠ n₂ * cos θ₂ := by
  have norm_sq (n θ : ℝ) : (n * sin θ) ^ 2 + (n * cos θ) ^ 2 = n ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
  intro hc
  apply hne ((sq_eq_sq₀ hn₁.le hn₂.le).mp ?_)
  rw [← norm_sq n₁ θ₁, ← norm_sq n₂ θ₂, hsnell, hc]

-- The p numerator is the reversed s numerator projected through the sum of the angles.
private lemma p_numerator_factor {n₁ n₂ θ₁ θ₂ : ℝ} (hsnell : snell n₁ n₂ θ₁ θ₂) :
    n₂ * cos θ₁ - n₁ * cos θ₂ = (n₂ * cos θ₂ - n₁ * cos θ₁) * cos (θ₁ + θ₂) := by
  calc
    _ = n₂ * cos ((θ₁ + θ₂) - θ₂) - n₁ * cos ((θ₁ + θ₂) - θ₁) := by simp
    _ = _ := by
      rw [cos_sub, cos_sub]
      unfold snell at hsnell
      linear_combination -sin (θ₁ + θ₂) * hsnell

-- Snell's law turns the tangent condition into equality of sines on their injective interval.
private lemma tan_eq_iff_complementary {n₁ n₂ θ₁ θ₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hθ₁ : θ₁ ∈ Set.Ico 0 (π / 2)) (hθ₂ : θ₂ ∈ Set.Ico 0 (π / 2))
    (hc₁ : 0 < cos θ₁) (hsnell : snell n₁ n₂ θ₁ θ₂) :
    tan θ₁ = n₂ / n₁ ↔ θ₁ + θ₂ = π / 2 := by
  have h₂ : θ₂ ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hθ₂.1, hθ₂.2.le⟩
  have hcomp : π / 2 - θ₁ ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (sub_nonneg.mpr hθ₁.2.le), sub_le_self _ hθ₁.1⟩
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc₁.ne' hn₁.ne', mul_comm (sin θ₁), hsnell,
    mul_right_inj' hn₂.ne', ← sin_pi_div_two_sub θ₁, injOn_sin.eq_iff h₂ hcomp]
  constructor <;> intro h <;> linarith

/-- For a planar interface between lossless nonmagnetic dielectrics with positive unequal
refractive indices, let the incidence and refraction angles, measured from the normal, lie in
`[0, π / 2)` and satisfy Snell's law without total internal reflection. With the Fresnel amplitude
coefficients `r_s` and `r_p` below, the perpendicular polarization always has nonzero reflection,
while the in-plane polarization has zero reflection exactly when `tan θ₁ = n₂ / n₁`, equivalently
when `θ₁ + θ₂ = π / 2`, so the reflected and refracted rays are perpendicular. At normal incidence
both reflectances, the squares of the real amplitude coefficients, equal `fresnelR n₁ n₂ ^ 2`.
The numerator convention for `r_p` is `n₂ * cos θ₁ - n₁ * cos θ₂`.

Snell's law from stationary travel time is provided by `EarthScience.snell_from_stationary`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New
Millennium Edition (Basic Books, 2010), Vol. I, Section 33-6, and Vol. II, Section 33-4,
Eqs. (33.51), (33.53), (33.55); L. Lundström, P. Jansson and J. Larsson, *Formulas and theory
for SK2300 Optical Physics*, KTH (2 September 2014), Sessions 2 and 5. -/
public theorem brewsterAngle_fresnelReflection {n₁ n₂ θ₁ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hne : n₁ ≠ n₂)
    (hθ₁ : θ₁ ∈ Set.Ico 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hsnell : snell n₁ n₂ θ₁ θ₂) (htrans : n₁ * Real.sin θ₁ < n₂) :
    let r_s : ℝ := (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) /
      (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)
    let r_p : ℝ := (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) /
      (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)
    r_s ≠ 0 ∧
    (r_p = 0 ↔ Real.tan θ₁ = n₂ / n₁) ∧
    (Real.tan θ₁ = n₂ / n₁ ↔ θ₁ + θ₂ = Real.pi / 2) ∧
    (θ₁ = 0 → r_s ^ 2 = fresnelR n₁ n₂ ^ 2 ∧ r_p ^ 2 = fresnelR n₁ n₂ ^ 2) := by
  have cos_pos {θ : ℝ} (h : θ ∈ Set.Ico 0 (π / 2)) : 0 < cos θ :=
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le h.1, h.2⟩
  have hc₁ := cos_pos hθ₁
  have hc₂ := cos_pos hθ₂
  have hs := s_numerator_ne hn₁ hn₂ hne hsnell
  have htan := tan_eq_iff_complementary hn₁ hn₂ hθ₁ hθ₂ hc₁ hsnell
  dsimp only
  refine ⟨div_ne_zero (sub_ne_zero.mpr hs) (by positivity), ?_, htan, ?_⟩
  · have hsum : θ₁ + θ₂ ∈ Set.Icc 0 π := ⟨add_nonneg hθ₁.1 hθ₂.1, by linarith [hθ₁.2, hθ₂.2]⟩
    have hcos : cos (θ₁ + θ₂) = 0 ↔ θ₁ + θ₂ = π / 2 := by
      rw [← cos_pi_div_two, injOn_cos.eq_iff hsum ⟨pi_div_two_pos.le, half_le_self pi_pos.le⟩]
    have hd : n₂ * cos θ₁ + n₁ * cos θ₂ ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hd, p_numerator_factor hsnell, mul_eq_zero,
      or_iff_right (sub_ne_zero.mpr hs.symm), hcos, htan]
  · rintro rfl
    simp only [snell, sin_zero, mul_zero] at hsnell htrans
    have hs₂ := (mul_eq_zero.mp hsnell.symm).resolve_left htrans.ne'
    obtain rfl : θ₂ = 0 := (sin_eq_zero_iff_of_lt_of_lt ((neg_lt_zero.mpr pi_pos).trans_le hθ₂.1)
      (by linarith [hθ₂.2, pi_pos])).mp hs₂
    simp only [cos_zero, mul_one, fresnelR, true_and]
    rw [← neg_sub n₁ n₂, add_comm n₂ n₁, neg_div, neg_sq]

end WantedExt.Physics
