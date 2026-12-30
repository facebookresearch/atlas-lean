/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence

/-!
# Exponential perfect adaptation of the integral-feedback loop

Let `a, b > 0` and let `r` be a constant input. The integral-feedback loop
`e' = -a e - b z + r`, `z' = e` has state matrix `A = [[-a, -b], [1, 0]]`. Then `A` is Hurwitz,
since `tr A = -a < 0 < b = det A`; the shifted state `η = (e, z - r/b)` of every solution
satisfies `η' = A η`; and there are `M, c > 0`, chosen before the input and the solution, with
`‖η(t)‖ ≤ M e^{-ct} ‖η(0)‖` for all `t ≥ 0` (`exponential_perfect_adaptation`). Consequently
`e(t) → 0` and `z(t) → r/b`, both at the same exponential rate: the output `e` returns to zero after
any constant input, which is perfect adaptation, for all `a, b > 0`.

Solutions are functions on `ℝ` with derivatives at every `t ≥ 0`, two-sided also at `t = 0`.
The norm is the sup norm on `Fin 2 → ℝ`.

## Main results

* `exponential_perfect_adaptation`: the Hurwitz property, the shifted linear equation, the
  uniform exponential estimate, the bounds on both coordinates and their limits.

## Proof

The trace–determinant test `isHurwitz_iff_trace_neg_and_det_pos` gives the Hurwitz property, and
`MathlibExt.Analysis.ODE.LinearizedStability.linear_globalSolution_decay` gives `M, c > 0` with
`‖x(t)‖ ≤ M e^{-ct} ‖x(0)‖` for every solution of `x' = A x` on `t ≥ 0`. The shifted state is such
a solution, and its coordinates are bounded by the sup norm.

## References

* [K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
  Engineers* (2nd ed., §7.4, (7.26)–(7.27), pp. 7-25–7-26)][astrom2021feedback]
  (not read; unverified).
-/

namespace Domains.Biology.Dynamics.IntegralFeedbackExponentialAdaptation

open Filter Topology
open scoped Matrix
open MathlibExt.Biology.Dynamics.PlanarStability (isHurwitz_iff_trace_neg_and_det_pos)

/-- **Exponential perfect adaptation of the integral-feedback loop.** Let `a, b > 0` and
`A = [[-a, -b], [1, 0]]`. Then:

1. `A` is Hurwitz;
2. there are `M, c > 0`, independent of the constant input `r` and of the solution, such that for
   every real `r` and every solution `(e, z)` of `e' = -a e - b z + r`, `z' = e` (derivatives at
   every `t ≥ 0`), the shifted state `η = (e, z - r/b)` satisfies `η' = A η` at every `t ≥ 0` and
   `‖η(t)‖ ≤ M e^{-ct} ‖η(0)‖` for all `t ≥ 0`, in the sup norm;
3. consequently `|e(t)|` and `|z(t) - r/b|` are at most `M e^{-ct} ‖η(0)‖` for all `t ≥ 0`, and
   `e(t) → 0` and `z(t) → r/b` as `t → ∞`.

Source: [K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
Engineers* (2nd ed., §7.4, (7.26)–(7.27), pp. 7-25–7-26)][astrom2021feedback]
(not read; unverified), for integral action; the stability and convergence argument for this
loop is the page's. -/
public theorem exponential_perfect_adaptation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (!![-a, -b; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz ∧
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ (r : ℝ) (e z : ℝ → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt e (-a * e t - b * z t + r) t) →
      (∀ t, 0 ≤ t → HasDerivAt z (e t) t) →
      (∀ t, 0 ≤ t → HasDerivAt (fun s ↦ ![e s, z s - r / b])
        ((!![-a, -b; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![e t, z t - r / b]) t) ∧
      (∀ t, 0 ≤ t →
        ‖![e t, z t - r / b]‖ ≤ M * Real.exp (-(c * t)) * ‖![e 0, z 0 - r / b]‖) ∧
      (∀ t, 0 ≤ t → |e t| ≤ M * Real.exp (-(c * t)) * ‖![e 0, z 0 - r / b]‖ ∧
        |z t - r / b| ≤ M * Real.exp (-(c * t)) * ‖![e 0, z 0 - r / b]‖) ∧
      Tendsto e atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 (r / b)) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![-a, -b; 1, 0] with hAdef
  have hA : A.IsHurwitz := by
    rw [isHurwitz_iff_trace_neg_and_det_pos]
    simp only [hAdef, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    constructor <;> nlinarith
  obtain ⟨M, c, hM, hc, hdecay'⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.linear_globalSolution_decay hA
  refine ⟨hA, M, c, hM, hc, fun r e z he hz ↦ ?_⟩
  have hb0 : b ≠ 0 := hb.ne'
  set η : ℝ → Fin 2 → ℝ := fun s ↦ ![e s, z s - r / b] with hηdef
  have hη (t : ℝ) (ht : 0 ≤ t) : HasDerivAt η (A *ᵥ η t) t := by
    have hv : A *ᵥ η t = ![-a * e t - b * z t + r, e t] := by
      ext i
      fin_cases i
      · simp [hAdef, hηdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp
        ring
      · simp [hAdef, hηdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [hηdef] using he t ht
    · simpa [hηdef] using (hz t ht).sub_const (r / b)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖η t‖ ≤ M * Real.exp (-(c * t)) * ‖η 0‖ :=
    hdecay' η hη t ht
  have hcomp (t : ℝ) (ht : 0 ≤ t) : |e t| ≤ M * Real.exp (-(c * t)) * ‖η 0‖ ∧
      |z t - r / b| ≤ M * Real.exp (-(c * t)) * ‖η 0‖ := by
    have h₀ : ‖η t 0‖ ≤ ‖η t‖ := norm_le_pi_norm (η t) 0
    have h₁ : ‖η t 1‖ ≤ ‖η t‖ := norm_le_pi_norm (η t) 1
    simp only [hηdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs] at h₀ h₁
    exact ⟨h₀.trans (hnorm t ht), h₁.trans (hnorm t ht)⟩
  have hdecay : Tendsto (fun t ↦ M * Real.exp (-(c * t)) * ‖η 0‖) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    have h' := (h.const_mul M).mul_const ‖η 0‖
    simpa [Function.comp_def] using h'
  have he₀ : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    exact (hcomp t ht).1
  have hz₀ : Tendsto (fun t ↦ z t - r / b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    exact (hcomp t ht).2
  refine ⟨hη, hnorm, hcomp, he₀, ?_⟩
  simpa using hz₀.add_const (r / b)

end Domains.Biology.Dynamics.IntegralFeedbackExponentialAdaptation
