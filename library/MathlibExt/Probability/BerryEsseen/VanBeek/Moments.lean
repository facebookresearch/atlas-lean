/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments and characteristic function of the normalized sum

The standardized law has second moment one and third absolute moment
at least one. Independence preserves standardization for every positive
sample size and gives a power formula for the characteristic function.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel
open scoped Real

variable {μ : Measure ℝ}

/-- A standardized law has second moment one, by its zero mean and
`variance_eq_integral`. -/
theorem second_moment (h : IsStandardizedLaw μ) : (∫ x, x ^ 2 ∂μ) = 1 := by
  simpa only [variance_eq_integral measurable_id.aemeasurable, id_eq, h.mean_zero, sub_zero]
    using h.variance_one

/-- The third absolute moment of a standardized law is at least one. -/
theorem third_moment_ge_one (h : IsStandardizedLaw μ) : 1 ≤ thirdMoment μ := by
  let := h.probability
  have hi : Integrable (fun x : ℝ => x ^ 2) μ :=
    (h.third_moment.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have h₁ := hi.const_mul (3 : ℝ)
  have h₂ := (thirdMoment_integrable h).const_mul (2 : ℝ)
  have hin := integral_mono h₁ (h₂.add (integrable_const (1 : ℝ))) (by
    intro x
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (show 0 ≤ 2 * |x| + 1 by positivity),
      sq_abs x])
  rw [integral_add' h₂ (integrable_const _), integral_const_mul, integral_const_mul,
    second_moment h, integral_const, probReal_univ, one_smul] at hin
  unfold thirdMoment
  linarith

/-- For a standardized law and every positive sample size the
normalized sum also has a standardized law. This uses
`IndepFun.variance_sum` and `IdentDistrib.variance_eq` for the
coordinates and `memLp_finsetSum` for the third moment. -/
theorem standardized_sum (h : IsStandardizedLaw μ) (n : ℕ+) :
    IsStandardizedLaw (normalizedLaw μ n) := by
  let := iidLaw_probability h
  let X (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hd (i : ℕ) : IdentDistrib (X i) id (iidLaw μ) μ := iidLaw_identDistrib h i
  have h₃ (i : ℕ) : MemLp (X i) 3 (iidLaw μ) := (hd i).memLp_iff.mpr h.third_moment
  have h₂ (i : ℕ) : MemLp (X i) 2 (iidLaw μ) := (h₃ i).mono_exponent (by norm_num)
  have hmean (i : ℕ) : (∫ ω, X i ω ∂iidLaw μ) = 0 := (hd i).integral_eq.trans h.mean_zero
  have hvar (i : ℕ) : variance (X i) (iidLaw μ) = 1 := (hd i).variance_eq.trans h.variance_one
  have hm := (normalizedSum_measurable n).aemeasurable (μ := iidLaw μ)
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  refine ⟨normalizedLaw_probability h n, ?_, ?_, ?_⟩
  · rw [normalizedLaw, integral_map (f := fun x => x) hm measurable_id.aestronglyMeasurable]
    change (∫ ω, (∑ i ∈ Finset.range n.val, X i ω) / √(n.val : ℝ) ∂iidLaw μ) = 0
    rw [integral_div, integral_finsetSum _ (fun i _ => (h₂ i).integrable (by norm_num))]
    simp [hmean]
  · have hs := IndepFun.variance_sum (s := Finset.range n.val) (fun i _ => h₂ i)
      (fun _ _ _ _ hij => (iidLaw_independent h).indepFun hij)
    rw [normalizedLaw, variance_map measurable_id.aemeasurable hm]
    change variance (fun ω => (∑ i ∈ Finset.range n.val, X i ω) / √(n.val : ℝ)) (iidLaw μ) = 1
    simp only [div_eq_mul_inv, variance_mul_const]
    rw [show (fun ω => ∑ i ∈ Finset.range n.val, X i ω) = ∑ i ∈ Finset.range n.val, X i by
      ext; simp, hs]
    simp only [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, inv_pow, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']
  rw [normalizedLaw, memLp_map_measure_iff measurable_id.aestronglyMeasurable hm]
  change MemLp (fun ω => (∑ i ∈ Finset.range n.val, X i ω) / √(n.val : ℝ)) 3 (iidLaw μ)
  simpa only [div_eq_mul_inv] using
    (memLp_finsetSum (Finset.range n.val) (fun i _ => h₃ i)).mul_const (√(n.val : ℝ))⁻¹

/-- For every standardized law and positive sample size, the
characteristic function of the normalized sum at `t` is the `n`th
power of that of the original law at `t/√n`, by
`charFun_inv_sqrt_mul_sum`. -/
theorem char_sum (h : IsStandardizedLaw μ) (n : ℕ+) (t : ℝ) :
    charFun (normalizedLaw μ n) t = (charFun μ (t / √(n.val : ℝ))) ^ n.val := by
  have he := charFun_inv_sqrt_mul_sum (n := n.val) (t := t) (iidLaw_independent h)
    (fun i => (iidLaw_identDistrib h i).trans (iidLaw_identDistrib h 0).symm)
  rw [iidLaw_map_eval h] at he
  unfold normalizedLaw normalizedSum
  simpa only [div_eq_inv_mul] using! he

end BerryEsseen.VanBeek
