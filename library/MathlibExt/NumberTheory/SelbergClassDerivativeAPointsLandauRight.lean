/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauContour
import MathlibExt.Analysis.MellinInverseProductOfTransforms
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLowerBound
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauSpectrum

/-!
# Resonant coefficients for Selberg derivatives

An exponential expansion on the right identifies the main term of the weighted sum with its
zero-frequency coefficient. For tuple expansions the denominator is a single exponential
whose exponent involves the logarithm of the integer product.
-/

open Complex Filter Asymptotics

namespace MetaMathlibExt

/-- The exponential of the logarithm of the product of positive natural numbers times `s`
is the product of their complex powers with exponent `s`. This is the positive natural-number
specialization of `MellinInverseProductOfTransforms.ofReal_prod_cpow`. -/
public lemma exp_log_nat_prod_mul {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i)
    (s : ℂ) : exp (↑(Real.log ((∏ i, n i : ℕ) : ℝ)) * s) = ∏ i, (n i : ℂ) ^ s := by
  have hp : 0 < ((∏ i, n i : ℕ) : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ hn i)
  rw [Complex.ofReal_log hp.le, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Nat.cast_prod, MellinInverseProductOfTransforms.ofReal_prod_cpow _ _
      (fun i ↦ Nat.cast_nonneg (n i))]
  simp

/-- Let `f = F^(k) - a`, with no zeros on `re z ≥ E₁` or on `re z ≤ E₂` at absolute
heights at least `τ`. If `x > 1` and `x^z f'(z)/f(z)` has an absolutely convergent expansion
`∑ wᵢ exp(uᵢ z)` sufficiently far right, with real frequencies taking only finitely many
values in `[-1,1]`, the weighted zero sum in the open strip up to height `t` equals `t/(2π)`
times the sum of the coefficients with `uᵢ = 0`, with error `O(log t)`. -/
public theorem SelbergClassFunction.landau_of_frequencies (F : SelbergClassFunction)
    (k : ℕ) (a : ℂ) {x E₂ E₁ τ E : ℝ} (hx : 1 < x)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ a)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ a)
    {ι : Type*} [Countable ι] (u : ι → ℝ) (w : ι → ℂ) (hu : (u '' {i | |u i| ≤ 1}).Finite)
    (he : ∀ s : ℂ, E ≤ s.re → HasSum (fun i ↦ w i * exp (u i * s))
      ((x : ℂ) ^ s * (iteratedDeriv (k + 1) F.toFun s / (iteratedDeriv k F.toFun s - a)))) :
    (fun t : ℝ ↦ (∑ᶠ z ∈ {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ 0 < z.im ∧ z.im < t ∧
        iteratedDeriv k F.toFun z = a},
      (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) z : ℂ) * (x : ℂ) ^ z) -
        (↑(t / (2 * Real.pi)) : ℂ) * (∑' i, if u i = 0 then w i else 0)) =O[atTop] Real.log := by
  let f (z : ℂ) := iteratedDeriv k F.toFun z - a
  obtain ⟨B, hB, hE, δ, hδ, hb⟩ := ((eventually_ge_atTop (E₁ + 1)).and
    ((eventually_ge_atTop E).and (F.eventually_lower_bound_iteratedDeriv_sub k a h₁))).exists
  obtain ⟨T, C, hC, h⟩ := F.hasLandauDiskBounds k a hδ hb h₁ h₂
  have hfin (S : Set ℂ) (hs : IsCompact S) : {z ∈ S | f z = 0}.Finite := by
    simpa only [f, sub_eq_zero] using F.finite_aPoints_of_isCompact k a h₁ hs
  have hf (z : ℂ) (hz : max 0 τ < z.im) : AnalyticAt ℂ f z := by
    have hne : z ≠ 1 := fun e ↦ by simpa [e] using (max_lt_iff.mp hz).1
    exact (F.analyticAt_iteratedDeriv k hne).fun_sub analyticAt_const
  have hloc (z : ℂ) (hz : max 0 τ < z.im) (he : f z = 0) : E₂ < z.re ∧ z.re < E₁ := by
    have hτ := (max_lt_iff.mp hz).2.le.trans (le_abs_self _)
    exact ⟨lt_of_not_ge fun hl ↦ h₂ z hl hτ (sub_eq_zero.mp he),
      lt_of_not_ge fun hr ↦ h₁ z hr (sub_eq_zero.mp he)⟩
  have hright (t : ℝ) : HasSum (fun i ↦ w i * exp (u i * (B + t * I)))
      ((x : ℂ) ^ ((B : ℂ) + t * I) * logDeriv f (B + t * I)) := by
    simpa only [logDeriv_apply, f, deriv_sub_const, iteratedDeriv_succ] using
      he (B + t * I) (by simpa using hE)
  simpa only [Landau.weightedZeroSum, f, sub_eq_zero] using
    Landau.weightedZeroSum_of_right_integral hfin hx hf hloc hB hC h
      (norm_integral_sub_zero_frequency_le hu hright)

end MetaMathlibExt
