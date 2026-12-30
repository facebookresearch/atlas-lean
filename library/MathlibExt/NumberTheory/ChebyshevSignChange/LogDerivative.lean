/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Disk
import MathlibExt.NumberTheory.ChebyshevSignChange.Growth
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Growth of the logarithmic derivative on the real axis

At odd integers `x > 1`, the gamma term in the logarithmic derivative of the completed beta
function involves harmonic numbers. The beta term tends to zero as `x` tends to infinity. For
every real bound, there is a real `R ≥ 1` where the real part of the logarithmic derivative of
the centered function exceeds this bound.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex DirichletCharacter Filter LSeries
open scoped Topology

private lemma beta_limit : Tendsto (fun x : ℝ => logDeriv chi.LFunction x) atTop (𝓝 0) := by
  let c (n : ℕ) := chi n
  have hc : abscissaOfAbsConv c ≤ 1 :=
    abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => chi.norm_le_one _⟩
  have hfin : abscissaOfAbsConv c < ⊤ := hc.trans_lt (by
    rw [← EReal.coe_one]; exact EReal.coe_lt_top 1)
  have hf : Tendsto (fun x : ℝ => LSeries c x) atTop (𝓝 1) := by
    simpa [c] using LSeries.tendsto_atTop hfin
  have hd : Tendsto (fun x : ℝ => LSeries (logMul c) x) atTop (𝓝 0) := by
    simpa [logMul] using LSeries.tendsto_atTop (f := logMul c)
      (by rwa [abscissaOfAbsConv_logMul])
  have ht := hd.neg.div hf one_ne_zero
  rw [neg_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have h : 1 < (x : ℂ).re := hx
  rw [logDeriv_apply, deriv_LFunction_eq_deriv_LSeries _ h, LFunction_eq_LSeries _ h,
    (LSeries_hasDerivAt (f := c) (s := x) (hc.trans_lt (by exact_mod_cast hx))).deriv]
  rfl

private lemma completed_log {x : ℂ} (hx : 1 < x.re) :
    logDeriv completed (x - 1 / 2) = logDeriv chi.LFunction x +
      (digamma ((x + 1) / 2) - log (Real.pi : ℂ)) / 2 := by
  let A (s : ℂ) := (Real.pi : ℂ) ^ (-(s + 1) / 2)
  let B (s : ℂ) := Gamma ((s + 1) / 2)
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : HasDerivAt A (A x * log (Real.pi : ℂ) * (-(1 : ℂ) / 2)) x :=
    (((hasDerivAt_id' x).add_const 1).neg.div_const 2).const_cpow (.inl hp)
  have hA0 : A x ≠ 0 := cpow_ne_zero_iff.mpr (.inl hp)
  have hpos : 0 < ((x + 1) / 2).re := by simp; linarith
  have hB0 : B x ≠ 0 := Gamma_ne_zero_of_re_pos hpos
  have hG := differentiableAt_Gamma ((x + 1) / 2) (by
    intro m h; rw [h, neg_re, natCast_re] at hpos; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hB : HasDerivAt B (deriv Gamma ((x + 1) / 2) * (1 / 2)) x :=
    hG.hasDerivAt.comp x (((hasDerivAt_id' x).add_const 1).div_const 2)
  have hf : chi.completedLFunction =ᶠ[𝓝 x] chi.LFunction * (A * B) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hx] with z hz
    have hne : Gammaℝ (z + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [Pi.mul_apply, Pi.mul_apply, LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)),
      chi_odd.gammaFactor_def]
    exact (div_mul_cancel₀ _ hne).symm
  have hch := LFunction_ne_zero_of_one_le_re chi (.inl chi_ne_one) hx.le
  have hshift : logDeriv completed (x - 1 / 2) = logDeriv chi.completedLFunction x := by
    have ht := (hasDerivAt_id' (x - 1 / 2)).add_const (1 / 2)
    have hd : HasDerivAt completed (deriv chi.completedLFunction x) (x - 1 / 2) := by
      have h := (differentiable_completedLFunction chi_ne_one
        (x - 1 / 2 + 1 / 2)).hasDerivAt.comp (x - 1 / 2) ht
      rw [sub_add_cancel, mul_one] at h
      exact h
    rw [logDeriv_apply, hd.deriv, completed, sub_add_cancel]; rfl
  rw [hshift, (logDeriv_congr_nhds hf).eq_of_nhds,
    logDeriv_mul (g := A * B) x hch (mul_ne_zero hA0 hB0) (differentiable_LFunction chi_ne_one _)
      (hA.differentiableAt.mul hB.differentiableAt),
    logDeriv_mul _ hA0 hB0 hA.differentiableAt hB.differentiableAt]
  congr 1
  rw [logDeriv_apply, logDeriv_apply, hA.deriv, hB.deriv, digamma_def, logDeriv_apply]
  change _ = (deriv Gamma ((x + 1) / 2) / B x - log (Real.pi : ℂ)) / 2
  field_simp
  ring

/-- For every real `C` there is a real `R ≥ 1` where the real part of the logarithmic derivative
of the centered completed beta function exceeds `C`. -/
public theorem log_deriv_unbounded (C : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ C < (logDeriv completed R).re := by
  have h := (continuous_re.tendsto _).comp beta_limit
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.eventually_const_lt (by simp : (-1 : ℝ) < (0 : ℂ).re))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hn, hx, hl⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop X)).and
      (ht.eventually (eventually_gt_atTop (2 * (C + 1) + Real.eulerMascheroniConstant +
        Real.log Real.pi))))).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := 2 * (n : ℝ) + 1
  have hx1 : 1 < x := by unfold x; linarith
  have hβ : -1 < (logDeriv chi.LFunction x).re := hX x (by unfold x; linarith)
  have hh := (Real.log_le_log (by linarith : 0 < (n : ℝ))
    (show (n : ℝ) ≤ ↑(n + 1 : ℕ) by push_cast; linarith)).trans (log_add_one_le_harmonic n)
  have he : ((x : ℂ) + 1) / 2 = (n : ℂ) + 1 := by unfold x; push_cast; ring
  refine ⟨x - 1 / 2, by unfold x; linarith, ?_⟩
  rw [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat, completed_log (x := x) hx1, he,
    digamma_nat_add_one, ← ofReal_log Real.pi_pos.le]
  simp only [add_re, div_ofNat_re, sub_re, ratCast_re, ofReal_re]
  change 2 * (C + 1) + Real.eulerMascheroniConstant + Real.log Real.pi < Real.log n at hl
  linarith

/-- For every real `a` satisfying `a² = 1`, the equality `|excess n| = a * excess n` fails for
arbitrarily large natural numbers `n`. -/
public theorem no_eventual_sign {a : ℝ} (ha : a ^ 2 = 1) :
    ¬ ∀ᶠ n in atTop, |excess n| = a * excess n := by
  intro hd
  obtain ⟨C, hC⟩ := log_deriv_bound (fun _ => zero_on_axis ha hd) (weight_forms ha hd).2
    completed_growth
  obtain ⟨R, hR, h⟩ := log_deriv_unbounded C
  exact h.not_ge (hC R hR)

end MathlibExt.NumberTheory.ChebyshevRace
