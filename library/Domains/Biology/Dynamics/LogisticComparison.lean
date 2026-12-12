/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier

/-!
# Comparison with the logistic equation

Let `r ≥ 0`, `K > 0` and `y₀ > 0`. A function `y` with `y 0 = y₀` whose derivative satisfies the
logistic differential inequality `y' ≤ r y (1 - y / K)` at every `t ≥ 0` (with one-sided
derivatives within `[0, ∞)`) stays below the explicit solution
`MathlibExt.Biology.Dynamics.Logistic.logistic r K y₀` of the logistic equation with the same
initial value, at every `t ≥ 0`. No sign condition on `y` is assumed.

Together with `tendsto_logistic_atTop` this gives the bound `lim sup y ≤ K` for `r > 0` that
population models derive by comparison with the logistic equation.

## Main results

* `le_logistic_of_hasDerivWithinAt`: the comparison `y t ≤ logistic r K y₀ t` for `t ≥ 0`.

## Implementation notes

With `L = logistic r K y₀`, the difference `w = y - L` satisfies
`w' ≤ r w (1 - (y + L) / K) ≤ r w` wherever `w > 0`, because there `y > L > 0`; the threshold
barrier `MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici` then keeps `w ≤ 0`,
after the one-sided derivatives are extended to two-sided ones with
`MathlibExt.Analysis.ODE.BarrierDissipation.hasDerivAt_extend`.

## References

* S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of a Lotka–Volterra
  competition model with both Allee and fear effects*, International Journal of Biomathematics 17
  (2024), no. 8, 2350077; arXiv:2303.04919 v1, Lemma 2.2 (the `lim sup` bound for the logistic
  differential inequality, used there for the proof of Proposition 2.3).
-/

@[expose] public section

open Set MathlibExt.Biology.Dynamics.Logistic

namespace Domains.Biology.Dynamics.LogisticComparison

/-- **Logistic comparison principle.** Let `r ≥ 0`, `K > 0` and `y₀ > 0`, and let `y y' : ℝ → ℝ`
with `y 0 = y₀`, where at every `t ≥ 0` the function `y` has derivative `y' t` within `[0, ∞)`
and `y' t ≤ r (y t) (1 - y t / K)`. Then `y t ≤ logistic r K y₀ t` for every `t ≥ 0`: `y` stays
below the solution of the logistic equation `x' = r x (1 - x / K)` with `x 0 = y₀`.

Source: derived here, by comparison with the explicit solution. The source's own version is what
this gives together with the convergence of the logistic solution to `K` for `r > 0`: Lemma 2.2 of
S. Chen, F. Chen, V. Srivastava and R. D. Parshad, International Journal of Biomathematics 17
(2024), no. 8, 2350077 (numbering as in arXiv:2303.04919 v1), states that `x' ≤ x (a - b x)` with
`a, b > 0` and `x(0) > 0` gives `lim sup x ≤ a / b`. -/
theorem le_logistic_of_hasDerivWithinAt {r K y₀ : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hy₀ : 0 < y₀)
    {y y' : ℝ → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (y' t) (Ici 0) t)
    (hle : ∀ t, 0 ≤ t → y' t ≤ r * y t * (1 - y t / K)) (h0 : y 0 = y₀) :
    ∀ t, 0 ≤ t → y t ≤ logistic r K y₀ t := by
  set L := logistic r K y₀ with hL
  have hden : ∀ t, 0 ≤ t → 0 < K + y₀ * (Real.exp (r * t) - 1) := fun t ht =>
    logistic_denom_pos hK hy₀ (Or.inl (mul_nonneg hr ht))
  have hLd : ∀ t, 0 ≤ t → HasDerivAt L (r * L t * (1 - L t / K)) t := fun t ht =>
    hasDerivAt_logistic hK.ne' (hden t ht).ne'
  have hLpos : ∀ t, 0 ≤ t → 0 < L t := fun t ht => by
    have := hden t ht
    rw [hL, logistic]
    positivity
  set Y : ℝ → ℝ := fun s => if 0 ≤ s then y s else y 0 + s • y' 0 with hY
  have hYd : ∀ t, 0 ≤ t → HasDerivAt Y (y' t) t := fun t ht =>
    MathlibExt.Analysis.ODE.BarrierDissipation.hasDerivAt_extend hy ht
  have hYeq : ∀ t, 0 ≤ t → Y t = y t := fun t ht => by simp [hY, ht]
  have key := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici
    (f := fun t => Y t - L t) (f' := fun t => y' t - r * L t * (1 - L t / K)) (c := 0) (L := r)
    (fun t ht => (hYd t ht).sub (hLd t ht))
    (by simp only [hYeq 0 le_rfl, h0, hL, logistic_zero _ hK.ne', sub_self, le_refl])
    (fun t ht hlt _ => by
      rw [hYeq t ht] at hlt ⊢
      have hLt := hLpos t ht
      have hyL : L t < y t := by linarith
      have hfac : r * y t * (1 - y t / K) - r * L t * (1 - L t / K) =
          r * (y t - L t) * (1 - (y t + L t) / K) := by
        field_simp
        ring
      have hsum : 0 < (y t + L t) / K := div_pos (by linarith) hK
      have h1 : r * (y t - L t) * (1 - (y t + L t) / K) ≤ r * (y t - L t - 0) := by
        have : 0 ≤ r * (y t - L t) := mul_nonneg hr (by linarith)
        nlinarith
      linarith [hle t ht])
  intro t ht
  have := key t ht
  rw [hYeq t ht] at this
  linarith

end Domains.Biology.Dynamics.LogisticComparison
