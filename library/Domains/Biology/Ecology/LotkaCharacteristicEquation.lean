/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.LotkaCharacteristicRoot
public import Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dominance of the real root of the Lotka characteristic equation

For a net maternity function `φ`, let `r` be the real root of `charFun φ r = 1`. This module
proves `re_lt_of_charFunComplex_eq_one`: every other complex root `z` of
`∫ e^{-za} φ(a) da = 1` satisfies `Re z < r`.

Write `z = x + iy`. Since `cos ≤ 1` and the weight `e^{-xa} φ(a)` is nonnegative, the real part
of the equation gives `charFun φ x ≥ 1 = charFun φ r`, so `x ≤ r` because `charFun φ` is strictly
decreasing. If `x = r`, then `∫ e^{-ra} φ(a) (1 - cos(ya)) da = 0`, and the integrand is
nonnegative, so it vanishes almost everywhere. Since `z ≠ r`, `y ≠ 0`, so `cos(ya) = 1` only on
the countable lattice `a ∈ (2π/y)ℤ`. Hence `φ = 0` almost everywhere, a contradiction.

## References

* J. H. Jones, "Population growth in continuous time", Stanford Spring Workshop in Formal
  Demography, 5 May 2008, "Non-real roots", slides 12 and 17–20, eqs. (10)–(12).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

open MeasureTheory Filter Topology Real
open Domains.Biology.Ecology.LotkaCharacteristicRoot (IsNetMaternity charFun)

/-- The characteristic function at a complex argument, `∫ e^{-za} φ(a) da`. -/
noncomputable def charFunComplex (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a : ℝ, Complex.exp (-(z * a)) * φ a

section Helpers

variable {φ : ℝ → ℝ}

private theorem integrable_complex_integrand (hφ : IsNetMaternity φ) (z : ℂ) :
    Integrable (fun a : ℝ => Complex.exp (-(z * a)) * φ a) := by
  refine (hφ.integrable_exp z.re).mono' ?_ (ae_of_all _ fun a => ?_)
  · exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable).mul
      (Complex.measurable_ofReal.comp hφ.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hφ.nonneg a)]
    simp [Complex.mul_re]

private theorem re_complex_exp (z : ℂ) (a : ℝ) :
    (Complex.exp (-(z * a))).re = exp (-(z.re * a)) * cos (z.im * a) := by
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem countable_setOf_cos_eq_one {y : ℝ} (hy : y ≠ 0) :
    {a : ℝ | cos (y * a) = 1}.Countable := by
  refine (Set.countable_range fun n : ℤ => (n : ℝ) * (2 * π) / y).mono fun a ha => ?_
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp ha
  exact ⟨n, show (n : ℝ) * (2 * π) / y = a by rw [hn, mul_div_cancel_left₀ a hy]⟩

end Helpers

/-- **Dominance of the real root** (Lotka; Jones 2008). Assuming `IsNetMaternity φ` (so `φ`
vanishes outside a bounded reproductive span), if `r` is the real root of `charFun φ r = 1`,
then since `φ` is a density, every complex root `z ≠ r` of `∫ e^{-za} φ(a) da = 1` satisfies
`Re z < r`. (For a law on an arithmetic lattice of span `d` this fails: `r + 2πik/d` are roots.)

Source: Jones, "Population growth in continuous time" (2008), slides 12 and 17–20,
eqs. (10)–(12). -/
public theorem re_lt_of_charFunComplex_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ)
    {r : ℝ} (hr : charFun φ r = 1) {z : ℂ} (hz : charFunComplex φ z = 1) (hzr : z ≠ r) :
    z.re < r := by
  have hint := integrable_complex_integrand hφ z
  have hgi : Integrable (fun a => exp (-(z.re * a)) * cos (z.im * a) * φ a) := by
    simpa [re_complex_exp] using hint.re
  have hg : ∫ a, exp (-(z.re * a)) * cos (z.im * a) * φ a = 1 := by
    have h := congrArg Complex.re hz
    rw [charFunComplex, ← RCLike.re_to_complex, ← integral_re hint] at h
    simpa [re_complex_exp] using h
  have hpt (a : ℝ) : 0 ≤ exp (-(z.re * a)) * φ a * (1 - cos (z.im * a)) :=
    mul_nonneg (mul_nonneg (exp_pos _).le (hφ.nonneg a)) (sub_nonneg.2 (cos_le_one _))
  have hhi := hφ.integrable_exp z.re
  have hle : 1 ≤ charFun φ z.re := by
    rw [← hg, charFun]
    refine integral_mono hgi hhi fun a => ?_
    have := hpt a
    simp only at this ⊢
    nlinarith
  have hre : z.re ≤ r := (Domains.Biology.Ecology.LotkaCharacteristicRoot.charFun_strictAnti
    hφ).le_iff_ge.mp (hr ▸ hle)
  refine hre.lt_of_ne fun heq => hφ.not_ae_eq_zero ?_
  have him : z.im ≠ 0 := fun h => hzr (Complex.ext (by simpa using heq) (by simpa using h))
  have hzero : ∫ a, exp (-(z.re * a)) * φ a * (1 - cos (z.im * a)) = 0 := by
    have hcf : charFun φ z.re = 1 := by rw [heq]; exact hr
    have hsub := integral_sub hhi hgi
    rw [hg, show (∫ a, exp (-(z.re * a)) * φ a) = charFun φ z.re from rfl, hcf,
      sub_self] at hsub
    rw [← hsub]
    congr 1
    funext a
    ring
  have hae := (integral_eq_zero_iff_of_nonneg hpt ((hhi.sub hgi).congr
    (ae_of_all _ fun a => by simp only [Pi.sub_apply]; ring))).mp hzero
  filter_upwards [hae, measure_eq_zero_iff_ae_notMem.mp
    ((countable_setOf_cos_eq_one him).measure_zero volume)] with a ha hcos
  have hcos' : 1 - cos (z.im * a) ≠ 0 := sub_ne_zero.2 (Ne.symm hcos)
  simpa [hcos', (exp_pos _).ne'] using ha

end WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted
