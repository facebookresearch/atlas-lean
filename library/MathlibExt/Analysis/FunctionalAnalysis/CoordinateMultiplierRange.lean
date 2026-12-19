/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Constants outside the shifted range

On the unit interval, a square-integrable preimage of a nonzero constant under the shifted
coordinate multiplier would yield an integrable reciprocal with a pole in the closed interval.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

/-- **Constants outside the shifted range.** On complex $L^2([0,1],dx)$ with Lebesgue measure,
let $M$ send $f$ to $x \mapsto x f(x)$. For every real $\lambda \in [0,1]$, including the
endpoints, and every $c \in \mathbb{C}$ with $c \ne 0$, the class of $x \mapsto c$ lies outside
$\operatorname{ran}(M - \lambda I)$, where $I$ denotes the identity. -/
theorem const_notMem_range_lpMulCLM_sub_algebraMap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {c : ℂ} (hc : c ≠ 0) :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let h : MemLp Complex.ofReal ∞ μ :=
      memLp_top_of_bound Complex.continuous_ofReal.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact hx.2)
    Lp.const 2 μ c ∉ Set.range (lpMulCLM Complex.ofReal h -
      algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) t) := by
  intro μ h
  rintro ⟨f, hf⟩
  -- The shift API gives the negative of the operator in the statement.
  have hs : MemLp (fun x : ℝ ↦ (t : ℂ) - x) ∞ μ := (memLp_top_const (t : ℂ)).sub h
  rw [← neg_sub, algebraMap_sub_lpMulCLM h t hs, neg_apply, neg_eq_iff_eq_neg,
    ← map_neg] at hf
  have hmul := lpMulCLM_apply hs f
  rw [hf] at hmul
  -- On a finite measure space, the real part of f / c is integrable.
  have hi : IntegrableOn (fun x ↦ (x - t)⁻¹) (Icc (0 : ℝ) 1) := by
    refine (((Lp.memLp f).integrable (by norm_num)).div_const c).re.congr ?_
    filter_upwards [hmul.symm.trans (Lp.coeFn_const 2 μ (-c))] with x hx
    change ((t : ℂ) - x) * f x = -c at hx
    have hinv : (((x - t)⁻¹ : ℝ) : ℂ) = f x / c := by
      rw [Complex.ofReal_inv, Complex.ofReal_sub]
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_div_assoc, ← neg_sub (t : ℂ), neg_mul, hx, neg_neg, div_self hc]
    rw [RCLike.re_to_complex, ← hinv, Complex.ofReal_re]
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi
  exact (intervalIntegrable_sub_inv_iff.mp hi').resolve_left zero_ne_one
    (by rwa [uIcc_of_le zero_le_one])

end MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator
