/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The radial Euler equation for one sector mode

For either characteristic exponent `p` the expression `r^p (r R' - p R)`
is constant along a solution. The two constants recover the coefficients
of the radial powers without any boundary or boundedness condition.
-/

open Set

namespace SectorMode

private theorem power_step {r : ℝ} (hr : 0 < r) (p : ℝ) :
    r ^ (p - 1) * r = r ^ p := by
  rw [← Real.rpow_add_one hr.ne', sub_add_cancel]

private theorem first_integral {I : Set ℝ} (hI : IsOpen I) (hc : IsConnected I)
    (hp : I ⊆ Ioi 0) {R : ℝ → ℝ} (hR : DifferentiableOn ℝ R I)
    (hdR : DifferentiableOn ℝ (deriv R) I) (p : ℝ)
    (he : ∀ r ∈ I, r ^ 2 * deriv (deriv R) r + r * deriv R r - p ^ 2 * R r = 0) :
    ∃ C : ℝ, ∀ r ∈ I, r ^ p * (r * deriv R r - p * R r) = C := by
  let F := fun r : ℝ => r ^ p * (r * deriv R r - p * R r)
  have hF (r : ℝ) (hr : r ∈ I) : HasDerivAt F 0 r := by
    have hr₀ : 0 < r := hp hr
    have h₁ := (hR.differentiableAt (hI.mem_nhds hr)).hasDerivAt
    have h₂ := (hdR.differentiableAt (hI.mem_nhds hr)).hasDerivAt
    have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr₀.ne')
    have h := hpow.fun_mul (((hasDerivAt_id' r).fun_mul h₂).fun_sub (h₁.const_mul p))
    have hz : p * r ^ (p - 1) * (r * deriv R r - p * R r) +
        r ^ p * (1 * deriv R r + r * deriv (deriv R) r - p * deriv R r) = 0 := by
      rw [← power_step hr₀ p]
      linear_combination r ^ (p - 1) * he r hr
    rw [hz] at h
    exact h
  exact hI.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (fun r hr => (hF r hr).differentiableAt.differentiableWithinAt)
    (fun ⦃r⦄ hr => (hF r hr).deriv)

private theorem power_deriv {r : ℝ} (hr : 0 < r) (A p : ℝ) :
    HasDerivAt (fun x : ℝ => A * x ^ p) (A * p * r ^ (p - 1)) r := by
  rw [mul_assoc A p]
  exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')).const_mul A

/-- **Radial powers for a sector mode.** Fix a positive opening angle `α` and a
positive integer `n`. Put `ν = nπ/α`. On any nonempty open interval `I` of positive
radii, a twice differentiable real function `R` satisfies `r² R″ + r R′ - ν² R = 0`
if and only if it is a linear combination of `r^ν` and `r^(-ν)` with constant
coefficients. Only the restriction to `I` matters. No continuity of `R″` is assumed.

Source: [V. Ivrii, *Partial Differential Equations* (§6.5.2, (6.4.3) recalled on
p. 232 and (6.5.13) on p. 233)][ivrii2021pde]. The equivalence on an arbitrary
positive interval is proved here for the displayed radial equation. -/
public theorem radial_euler_iff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsConnected I) (hp : I ⊆ Ioi 0)
    {R : ℝ → ℝ} (hR : DifferentiableOn ℝ R I) (hdR : DifferentiableOn ℝ (deriv R) I) :
    let ν := (n : ℝ) * Real.pi / α
    (∀ r ∈ I, r ^ 2 * deriv (deriv R) r + r * deriv R r - ν ^ 2 * R r = 0) ↔
      ∃ A B : ℝ, ∀ r ∈ I, R r = A * r ^ ν + B * r ^ (-ν) := by
  intro ν
  have hν : 0 < ν := div_pos (mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos) hα
  constructor
  · intro he
    obtain ⟨C, hC⟩ := first_integral hI hc hp hR hdR ν he
    obtain ⟨D, hD⟩ := first_integral hI hc hp hR hdR (-ν) (by simpa only [neg_sq] using he)
    refine ⟨D / (2 * ν), -C / (2 * ν), ?_⟩
    intro r hr
    have hr₀ : 0 < r := hp hr
    have hpow := (Real.rpow_pos_of_pos hr₀ ν).ne'
    rw [← hD r hr, ← hC r hr, Real.rpow_neg hr₀.le]
    field_simp
    ring
  · rintro ⟨A, B, h⟩ r hr
    have heq : I.EqOn R (fun x => A * x ^ ν + B * x ^ (-ν)) := by
      intro x hx
      exact h x hx
    have hd : I.EqOn (deriv R) (fun x =>
        A * ν * x ^ (ν - 1) + B * (-ν) * x ^ (-ν - 1)) := by
      intro x hx
      rw [heq.deriv hI hx]
      exact ((power_deriv (hp hx) A ν).fun_add (power_deriv (hp hx) B (-ν))).deriv
    have hr₀ : 0 < r := hp hr
    have h₁ : deriv R r = A * ν * r ^ (ν - 1) + B * (-ν) * r ^ (-ν - 1) := hd hr
    have h₂ := (power_deriv hr₀ (A * ν) (ν - 1)).fun_add
      (power_deriv hr₀ (B * (-ν)) (-ν - 1))
    rw [hd.deriv hI hr, h₂.deriv, h₁, h r hr]
    rw [← power_step hr₀ ν, ← power_step hr₀ (-ν),
      ← power_step hr₀ (ν - 1), ← power_step hr₀ (-ν - 1)]
    ring

end SectorMode
