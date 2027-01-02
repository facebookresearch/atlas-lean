/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.ENNReal.Basic

/-!
# The kinetic cost of the mean-field vaccine distribution problem

Lee, Liu, Li and Osher (2021) pose vaccine distribution as a mean-field control problem: on a
domain, the densities of the susceptible, infected, recovered and vaccine compartments move with
momenta `m = ρ v`, which are controls, and the planner minimises a cost whose transport part is,
for each compartment `i` with weight `αᵢ > 0`,

`Fᵢ(ρ, m) = αᵢ |m|² / (2 ρ)` for `ρ > 0`, `Fᵢ(0, 0) = 0`, and `Fᵢ(0, m) = ∞` for `m ≠ 0`,

the Benamou–Brenier form of the kinetic energy `(αᵢ / 2) ρ |v|²`. This module defines that cost
(`kinetic`) and proves two of the three properties the source asserts of it: it is positively
`1`-homogeneous (`kinetic_smul`) and convex (`kinetic_convex`). Lower semicontinuity, the third,
is not proved here.

A negative density has no meaning in the model, and `kinetic` takes the value `∞` there, the
usual convention for the perspective of a convex function; with it the cost is convex on the
whole of `ℝ × E`, and the homogeneity needs no hypothesis on the sign of the density. The cost
takes values in `ℝ≥0∞`, where the infinite value is an ordinary element.

Source: Wonjun Lee, Siting Liu, Wuchen Li and Stanley Osher, *Mean field control problems for
vaccine distribution*, [arXiv:2104.11887v3](https://arxiv.org/abs/2104.11887v3) (July 2022),
§2.3, where the kinetic cost (2.5) is displayed and the convexity, lower semicontinuity and
`1`-homogeneity of each `Fᵢ` are asserted. Published as Research in the Mathematical Sciences 9
(2022) 51; its numbering and text were not checked.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Epidemiology.MeanFieldVaccineControl

open scoped ENNReal

section Cost

variable {E : Type*} [NormedAddCommGroup E]

open scoped Classical in
/-- **The kinetic cost in Benamou–Brenier form.** For a weight `a`, a density `ρ` and a momentum
`m`, this is `ENNReal.ofReal` of `a ‖m‖² / (2 ρ)` where the density is positive, so that a negative
weight is clipped to cost `0`; it is `0` at zero density and zero momentum, and `∞` elsewhere: at
zero density with nonzero momentum, since a compartment cannot move where it is absent, and at every
negative density. -/
noncomputable def kinetic (a ρ : ℝ) (m : E) : ℝ≥0∞ :=
  if 0 < ρ then ENNReal.ofReal (a * ‖m‖ ^ 2 / (2 * ρ))
  else if ρ = 0 ∧ m = 0 then 0 else ⊤

/-- For a positive density the kinetic cost is `ENNReal.ofReal` of `a ‖m‖² / (2 ρ)`. -/
theorem kinetic_of_pos (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (m : E) :
    kinetic a ρ m = ENNReal.ofReal (a * ‖m‖ ^ 2 / (2 * ρ)) := by
  simp [kinetic, hρ]

/-- At zero density and zero momentum the kinetic cost vanishes. -/
theorem kinetic_zero_zero (a : ℝ) : kinetic a 0 (0 : E) = 0 := by
  simp [kinetic]

/-- At zero density and nonzero momentum the kinetic cost is infinite: a compartment cannot move
where it is absent. -/
theorem kinetic_zero_of_ne (a : ℝ) {m : E} (hm : m ≠ 0) : kinetic a 0 m = ⊤ := by
  simp [kinetic, hm]

/-- At a negative density the kinetic cost is infinite. -/
theorem kinetic_of_neg (a : ℝ) {ρ : ℝ} (hρ : ρ < 0) (m : E) : kinetic a ρ m = ⊤ := by
  simp [kinetic, not_lt.2 hρ.le, hρ.ne]

/-- The kinetic cost is finite exactly at a positive density, or at zero density and zero
momentum. -/
theorem kinetic_ne_top_iff (a : ℝ) (ρ : ℝ) (m : E) :
    kinetic a ρ m ≠ ⊤ ↔ 0 < ρ ∨ (ρ = 0 ∧ m = 0) := by
  constructor
  · intro h
    rcases lt_trichotomy 0 ρ with hρ | hρ | hρ
    · exact Or.inl hρ
    · subst hρ
      by_cases hm : m = 0
      · exact Or.inr ⟨rfl, hm⟩
      · exact absurd (kinetic_zero_of_ne a hm) h
    · exact absurd (kinetic_of_neg a hρ m) h
  · rintro (hρ | ⟨hρ, hm⟩)
    · rw [kinetic_of_pos a hρ]; exact ENNReal.ofReal_ne_top
    · subst hρ; subst hm; rw [kinetic_zero_zero]; exact ENNReal.zero_ne_top

end Cost

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The kinetic cost is positively `1`-homogeneous.** Scaling a density and its momentum by the
same positive factor scales the cost by that factor, at every density and momentum. -/
theorem kinetic_smul {c : ℝ} (hc : 0 < c) (a ρ : ℝ) (m : E) :
    kinetic a (c * ρ) (c • m) = ENNReal.ofReal c * kinetic a ρ m := by
  have hcm : (c • m = 0) ↔ (m = 0) := by
    constructor
    · intro h
      exact (smul_eq_zero.mp h).resolve_left hc.ne'
    · intro h
      rw [h, smul_zero]
  have hcρ : (0 < c * ρ) ↔ (0 < ρ) := by
    constructor
    · intro h
      by_contra hr
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hr)))
    · intro h
      exact mul_pos hc h
  have hcz : (c * ρ = 0) ↔ (ρ = 0) := by
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hc.ne'
    · intro h
      rw [h, mul_zero]
  have hcne : ENNReal.ofReal c ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hc
  have hctop : ENNReal.ofReal c * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top hcne
  by_cases h1 : 0 < ρ
  · rw [kinetic_of_pos a (hcρ.2 h1), kinetic_of_pos a h1, ← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    field_simp
  · by_cases h2 : ρ = 0 ∧ m = 0
    · obtain ⟨hz, hm0⟩ := h2
      subst hz
      subst hm0
      simp [kinetic]
    · have hne : ¬ (c * ρ = 0 ∧ c • m = 0) := by
        rintro ⟨ha1, ha2⟩
        exact h2 ⟨hcz.1 ha1, hcm.1 ha2⟩
      have e1 : kinetic a (c * ρ) (c • m) = ⊤ := by
        by_contra hcon
        rcases (kinetic_ne_top_iff a (c * ρ) (c • m)).1 hcon with hp | ⟨hz1, hz2⟩
        · exact h1 (hcρ.1 hp)
        · exact hne ⟨hz1, hz2⟩
      have e2 : kinetic a ρ m = ⊤ := by
        by_contra hcon
        rcases (kinetic_ne_top_iff a ρ m).1 hcon with hp | hz
        · exact h1 hp
        · exact h2 hz
      rw [e1, e2, hctop]

end Homogeneity

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The identity behind the convexity of the kinetic cost.** For positive weights `s` and `t`
and vectors `x` and `y` of a real inner product space,
`‖x‖² / s + ‖y‖² / t - ‖x + y‖² / (s + t) = ‖t • x - s • y‖² / (s t (s + t))`,
so the left side is nonnegative. -/
theorem sq_div_add_sq_div_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : E) :
    ‖x‖ ^ 2 / s + ‖y‖ ^ 2 / t - ‖x + y‖ ^ 2 / (s + t)
      = ‖t • x - s • y‖ ^ 2 / (s * t * (s + t)) := by
  have hst : 0 < s + t := by linarith
  have hadd : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_add_self, real_inner_comm y x]
    ring
  have hsub : ‖t • x - s • y‖ ^ 2
      = t ^ 2 * ‖x‖ ^ 2 - 2 * (s * t) * inner ℝ x y + s ^ 2 * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_sub_self]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
    ring
  rw [hadd, hsub]
  field_simp
  ring

/-- **The kinetic cost is subadditive in the Benamou–Brenier form.** For positive densities the
cost of a sum of momenta over the summed density is at most the sum of the separate costs; this
inequality is what makes the cost convex. -/
theorem sq_div_add_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : E) :
    ‖x + y‖ ^ 2 / (s + t) ≤ ‖x‖ ^ 2 / s + ‖y‖ ^ 2 / t := by
  have h := sq_div_add_sq_div_sub hs ht x y
  have hpos : 0 < s * t * (s + t) := by positivity
  have hnn : 0 ≤ ‖t • x - s • y‖ ^ 2 / (s * t * (s + t)) :=
    div_nonneg (sq_nonneg _) hpos.le
  linarith

/-- **The kinetic cost is convex at positive densities.** -/
theorem kinetic_convex_pos {a : ℝ} (ha : 0 ≤ a) {ρ₁ ρ₂ θ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hθ : 0 < θ) (hθ' : θ < 1) (m₁ m₂ : E) :
    kinetic a (θ * ρ₁ + (1 - θ) * ρ₂) (θ • m₁ + (1 - θ) • m₂)
      ≤ ENNReal.ofReal θ * kinetic a ρ₁ m₁ + ENNReal.ofReal (1 - θ) * kinetic a ρ₂ m₂ := by
  have hθ1 : 0 < 1 - θ := by linarith
  have hs : 0 < θ * ρ₁ := mul_pos hθ hρ₁
  have ht : 0 < (1 - θ) * ρ₂ := mul_pos hθ1 hρ₂
  have hsum : 0 < θ * ρ₁ + (1 - θ) * ρ₂ := by linarith
  rw [kinetic_of_pos a hsum, kinetic_of_pos a hρ₁, kinetic_of_pos a hρ₂,
    ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul hθ1.le, ← ENNReal.ofReal_add
      (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have key := sq_div_add_le hs ht (θ • m₁) ((1 - θ) • m₂)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg hθ1.le] at key
  have e₁ : (θ * ‖m₁‖) ^ 2 / (θ * ρ₁) = θ * (‖m₁‖ ^ 2 / ρ₁) := by
    field_simp
  have e₂ : ((1 - θ) * ‖m₂‖) ^ 2 / ((1 - θ) * ρ₂) = (1 - θ) * (‖m₂‖ ^ 2 / ρ₂) := by
    field_simp
  rw [e₁, e₂] at key
  have h2 := mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ a / 2)
  have lhs_eq : a * ‖θ • m₁ + (1 - θ) • m₂‖ ^ 2 / (2 * (θ * ρ₁ + (1 - θ) * ρ₂))
      = a / 2 * (‖θ • m₁ + (1 - θ) • m₂‖ ^ 2 / (θ * ρ₁ + (1 - θ) * ρ₂)) := by
    field_simp
  have rhs_eq : a / 2 * (θ * (‖m₁‖ ^ 2 / ρ₁) + (1 - θ) * (‖m₂‖ ^ 2 / ρ₂))
      = θ * (a * ‖m₁‖ ^ 2 / (2 * ρ₁)) + (1 - θ) * (a * ‖m₂‖ ^ 2 / (2 * ρ₂)) := by
    field_simp
  rw [lhs_eq, ← rhs_eq]
  exact h2

/-- **The kinetic cost is convex.** For a nonnegative weight and a convex combination with
weights `θ` and `1 - θ`, the cost at the combined state is at most the combination of the costs,
at every pair of densities and momenta. This is the convexity the source asserts for each `Fᵢ`,
and it holds on the whole space: the infinite value at a negative density, and at zero density
with nonzero momentum, is what makes it hold off the positive quadrant. -/
theorem kinetic_convex {a : ℝ} (ha : 0 ≤ a) (ρ₁ ρ₂ : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (m₁ m₂ : E) :
    kinetic a (θ * ρ₁ + (1 - θ) * ρ₂) (θ • m₁ + (1 - θ) • m₂)
      ≤ ENNReal.ofReal θ * kinetic a ρ₁ m₁ + ENNReal.ofReal (1 - θ) * kinetic a ρ₂ m₂ := by
  have hθ1 : 0 < 1 - θ := by linarith
  have hθne : ENNReal.ofReal θ ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hθ
  have hθ1ne : ENNReal.ofReal (1 - θ) ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hθ1
  by_cases h₁ : kinetic a ρ₁ m₁ = ⊤
  · rw [h₁, ENNReal.mul_top hθne, top_add]
    exact le_top
  by_cases h₂ : kinetic a ρ₂ m₂ = ⊤
  · rw [h₂, ENNReal.mul_top hθ1ne, add_top]
    exact le_top
  rcases (kinetic_ne_top_iff a ρ₁ m₁).1 h₁ with hp₁ | ⟨hz₁, hm₁⟩
  · rcases (kinetic_ne_top_iff a ρ₂ m₂).1 h₂ with hp₂ | ⟨hz₂, hm₂⟩
    · exact kinetic_convex_pos ha hp₁ hp₂ hθ hθ' m₁ m₂
    · subst hz₂
      subst hm₂
      have hL : θ * ρ₁ + (1 - θ) * 0 = θ * ρ₁ := by ring
      have hM : θ • m₁ + (1 - θ) • (0 : E) = θ • m₁ := by simp
      rw [hL, hM, kinetic_zero_zero, mul_zero, add_zero, kinetic_smul hθ a ρ₁ m₁]
  · subst hz₁
    subst hm₁
    have hL : θ * 0 + (1 - θ) * ρ₂ = (1 - θ) * ρ₂ := by ring
    have hM : θ • (0 : E) + (1 - θ) • m₂ = (1 - θ) • m₂ := by simp
    rw [hL, hM, kinetic_zero_zero, mul_zero, zero_add, kinetic_smul hθ1 a ρ₂ m₂]

end Convexity

end Domains.Biology.Epidemiology.MeanFieldVaccineControl
