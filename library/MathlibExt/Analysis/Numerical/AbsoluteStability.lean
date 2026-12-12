/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic

@[expose] public section

/-!
# Absolute stability, A-stability and the implicit Euler method

For a linear multistep method `M` (as `LinearMultistepData`), `stabilityPoly M h̄` is
`π(z; h̄) = ρ(z) − h̄ σ(z)` over `ℂ`. `M` is absolutely stable at `h̄` when `π(·; h̄)` has
degree exactly `k` and every root of `π(·; h̄)` lies in the open unit disk;
`absoluteStabilityRegion M` is the set of such `h̄`, and `IsAStable M` says it contains the open
left half-plane. This module proves:

* `absoluteStabilityRegion_explicitEuler`: explicit Euler has `R_A = {h̄ : |1 + h̄| < 1}`;
* `degree_stabilityPoly_oneStep_eq_one_iff`: for a one-step method the degree condition is
  `α₁ − h̄ β₁ ≠ 0`;
* `isRoot_implicitEuler_iff`, `absoluteStabilityRegion_implicitEuler`: implicit Euler has
  `π(z; h̄) = (1 − h̄) z − 1`, whose only root for `h̄ ≠ 1` is `1/(1 − h̄)`, so
  `R_A = {h̄ : |1 − h̄| > 1}`;
* `isAStable_implicitEuler`: implicit Euler is A-stable.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, §3.6 (78) and Definition 9, §4
  Definition 10 and Exercise 6(a), §4.1 Definition 11 and the example before it.
-/

open Polynomial

namespace MathlibExt.Analysis.Numerical

namespace LinearMultistepData

variable {k : ℕ} (M : LinearMultistepData k)

/-- The stability polynomial `π(z; h̄) = ρ(z) − h̄ σ(z)`, with the real characteristic polynomials
viewed over `ℂ`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §3.6, the stability polynomial (78). -/
noncomputable def stabilityPoly (hbar : ℂ) : ℂ[X] :=
  M.rho.map (algebraMap ℝ ℂ) - C hbar * M.sigma.map (algebraMap ℝ ℂ)

/-- Absolute stability at `h̄`: `π(·; h̄)` has degree exactly `k` (for a method built from
coefficients, this says `α_k − h̄ β_k ≠ 0`), and every root `r` of `π(·; h̄)` has `|r| < 1`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §3.6,
Definition 9, and §4, Definition 10. -/
def IsAbsolutelyStable (hbar : ℂ) : Prop :=
  (M.stabilityPoly hbar).degree = k ∧ ∀ r : ℂ, (M.stabilityPoly hbar).IsRoot r → ‖r‖ < 1

/-- The region of absolute stability `R_A`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §4,
Definition 10. -/
def absoluteStabilityRegion : Set ℂ := {hbar | M.IsAbsolutelyStable hbar}

/-- An interval of absolute stability: a real interval `(a, b)` on which the method is absolutely
stable.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §3.6,
Definition 9. -/
def IsIntervalOfAbsoluteStability (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, M.IsAbsolutelyStable (x : ℂ)

/-- A-stability: the region of absolute stability contains the open left half-plane.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §4.1,
Definition 11. -/
def IsAStable : Prop := {hbar : ℂ | hbar.re < 0} ⊆ M.absoluteStabilityRegion

end LinearMultistepData

/-- The explicit Euler method `y_{n+1} − y_n = h f(x_n, y_n)`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §3, Example 3. -/
noncomputable def explicitEuler : LinearMultistepData 1 :=
  linearMultistepMethod 1 one_pos ![-1, 1] ![1, 0] (by simp) (Or.inl (by simp))

/-- The implicit Euler method `y_{n+1} − y_n = h f(x_{n+1}, y_{n+1})`, with `ρ(z) = z − 1` and
`σ(z) = z`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2022), §3, Example 3,
and §4.1, the example before Definition 11. -/
noncomputable def implicitEuler : LinearMultistepData 1 :=
  linearMultistepMethod 1 one_pos ![-1, 1] ![0, 1] (by simp) (Or.inl (by simp))

/-- The stability polynomial of a one-step method evaluated at `r`:
`π(r; h̄) = α₀ + α₁ r − h̄ (β₀ + β₁ r)`.

Derived here. -/
theorem eval_stabilityPoly_oneStep {α β : Fin 2 → ℝ} (hα : α (Fin.last 1) ≠ 0)
    (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) (hbar r : ℂ) :
    ((linearMultistepMethod 1 one_pos α β hα h₀).stabilityPoly hbar).eval r =
      ((α 0 : ℂ) + (α 1 : ℂ) * r) - hbar * ((β 0 : ℂ) + (β 1 : ℂ) * r) := by
  simp [LinearMultistepData.stabilityPoly, linearMultistepMethod, ofFn_eq_sum_monomial,
    Fin.sum_univ_two]

/-- The stability polynomial of a one-step method is
`π(z; h̄) = (α₁ − h̄ β₁) z + (α₀ − h̄ β₀)`.

Derived here. -/
theorem stabilityPoly_oneStep {α β : Fin 2 → ℝ} (hα : α (Fin.last 1) ≠ 0)
    (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) (hbar : ℂ) :
    (linearMultistepMethod 1 one_pos α β hα h₀).stabilityPoly hbar =
      C ((α 1 : ℂ) - hbar * (β 1 : ℂ)) * X + C ((α 0 : ℂ) - hbar * (β 0 : ℂ)) := by
  simp only [LinearMultistepData.stabilityPoly, linearMultistepMethod, ofFn_eq_sum_monomial,
    ← C_mul_X_pow_eq_monomial, map_sub, map_mul]
  simp
  ring

/-- **The degree condition for a one-step method.** `π(·; h̄)` has degree exactly `1` if and only
if `α₁ − h̄ β₁ ≠ 0`.

Derived here. -/
theorem degree_stabilityPoly_oneStep_eq_one_iff {α β : Fin 2 → ℝ} (hα : α (Fin.last 1) ≠ 0)
    (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) (hbar : ℂ) :
    ((linearMultistepMethod 1 one_pos α β hα h₀).stabilityPoly hbar).degree = (1 : ℕ) ↔
      (α 1 : ℂ) - hbar * (β 1 : ℂ) ≠ 0 := by
  rw [stabilityPoly_oneStep]
  constructor
  · intro h h0
    rw [h0, C_0, zero_mul, zero_add] at h
    have := degree_C_le (a := (α 0 : ℂ) - hbar * (β 0 : ℂ))
    rw [h] at this
    exact absurd this (by decide)
  · intro h
    rw [degree_linear h]; rfl

/-- **The region of absolute stability of the explicit Euler method.** Its stability polynomial is
`z − (1 + h̄)`, so `R_A = {h̄ : |1 + h̄| < 1}`.

Derived here.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §4, Exercise 6(a) and its solution. -/
theorem absoluteStabilityRegion_explicitEuler :
    explicitEuler.absoluteStabilityRegion = {hbar : ℂ | ‖1 + hbar‖ < 1} := by
  ext hbar
  have hev : ∀ r : ℂ, (explicitEuler.stabilityPoly hbar).IsRoot r ↔ r = 1 + hbar := fun r => by
    have e : (explicitEuler.stabilityPoly hbar).eval r = r - (1 + hbar) := by
      rw [explicitEuler, eval_stabilityPoly_oneStep]; simp; ring
    rw [IsRoot.def, e, sub_eq_zero]
  have hc : (explicitEuler.stabilityPoly hbar).degree = (1 : ℕ) := by
    rw [explicitEuler, degree_stabilityPoly_oneStep_eq_one_iff]; simp
  simp only [LinearMultistepData.absoluteStabilityRegion, LinearMultistepData.IsAbsolutelyStable,
    Set.mem_ofPred_eq, hev]
  constructor
  · rintro ⟨-, h⟩; exact h _ rfl
  · intro h; exact ⟨hc, fun r hr => hr ▸ h⟩

/-- The implicit Euler method's stability polynomial at `r` is `(1 − h̄) r − 1`.

Derived here.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §4.1, the example before Definition 11. -/
theorem eval_stabilityPoly_implicitEuler (hbar r : ℂ) :
    (implicitEuler.stabilityPoly hbar).eval r = (1 - hbar) * r - 1 := by
  rw [implicitEuler, eval_stabilityPoly_oneStep]; simp; ring

/-- The degree condition for implicit Euler: `π(·; h̄)` has degree `1` exactly when `h̄ ≠ 1`.

Derived here. -/
theorem degree_stabilityPoly_implicitEuler_eq_one_iff (hbar : ℂ) :
    (implicitEuler.stabilityPoly hbar).degree = (1 : ℕ) ↔ (1 : ℂ) - hbar ≠ 0 := by
  rw [implicitEuler, degree_stabilityPoly_oneStep_eq_one_iff]; simp

/-- For `h̄ ≠ 1` the only root of the implicit Euler stability polynomial is `1/(1 − h̄)`.

Derived here.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §4.1, the example before Definition 11. -/
theorem isRoot_implicitEuler_iff {hbar : ℂ} (h : hbar ≠ 1) (r : ℂ) :
    (implicitEuler.stabilityPoly hbar).IsRoot r ↔ r = (1 - hbar)⁻¹ := by
  have h1 : (1 : ℂ) - hbar ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [IsRoot.def, eval_stabilityPoly_implicitEuler, sub_eq_zero]
  exact ⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by rw [h, mul_inv_cancel₀ h1]⟩

/-- **The region of absolute stability of the implicit Euler method** is
`{h̄ : |1 − h̄| > 1}`; the value `h̄ = 1` is excluded by the degree condition.

Derived here.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §4.1, the example before Definition 11. -/
theorem absoluteStabilityRegion_implicitEuler :
    implicitEuler.absoluteStabilityRegion = {hbar : ℂ | 1 < ‖1 - hbar‖} := by
  ext hbar
  have hc := degree_stabilityPoly_implicitEuler_eq_one_iff hbar
  simp only [LinearMultistepData.absoluteStabilityRegion, LinearMultistepData.IsAbsolutelyStable,
    Set.mem_ofPred_eq, hc]
  constructor
  · rintro ⟨h0, h⟩
    have hne : hbar ≠ 1 := fun e => h0 (by rw [e, sub_self])
    have := h _ ((isRoot_implicitEuler_iff hne _).mpr rfl)
    rw [norm_inv] at this
    exact (inv_lt_one₀ (norm_pos_iff.mpr h0)).mp this
  · intro h
    have h0 : (1 : ℂ) - hbar ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
    have hne : hbar ≠ 1 := fun e => h0 (by rw [e, sub_self])
    refine ⟨h0, fun r hr => ?_⟩
    rw [(isRoot_implicitEuler_iff hne r).mp hr, norm_inv]
    exact inv_lt_one_of_one_lt₀ h

/-- **The implicit Euler method is A-stable.** For `Re h̄ < 0`, `|1 − h̄| ≥ Re(1 − h̄) > 1`.

Derived here.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University
of Oxford, version of 2 March 2022, §4.1, the example before Definition 11. -/
theorem isAStable_implicitEuler : implicitEuler.IsAStable := by
  intro hbar (hre : hbar.re < 0)
  rw [absoluteStabilityRegion_implicitEuler]
  have := Complex.re_le_norm (1 - hbar)
  simp only [Complex.sub_re, Complex.one_re] at this
  exact show 1 < ‖1 - hbar‖ by linarith

end MathlibExt.Analysis.Numerical
