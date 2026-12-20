/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Geometric coefficients and the extreme Dirichlet abscissae

For any fixed complex parameter, a natural power of the index dominates the real power
appearing in the term norm. Multiplication by a decaying geometric sequence beats that
natural power, both for the decaying coefficients and for the reciprocals of the growing terms.
-/

namespace MathlibExt.NumberTheory
open Filter Topology

private lemma decay (t : ℝ) : Summable (fun n : ℕ ↦ (n : ℝ)^t * (1/2 : ℝ)^n) := by
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have h := summable_pow_mul_geometric_of_norm_lt_one k (r := (1/2 : ℝ)) (by norm_num)
  apply h.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity)]; apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hk).trans_eq (Real.rpow_natCast ..)

/-- **Geometric coefficients realize both infinite abscissae of absolute convergence.**
With coefficients $2^n$ the terms grow without bound in norm for every complex argument,
and the abscissa of absolute convergence is $+\infty$; with coefficients $2^{-n}$ the series
converges absolutely at every complex argument, and the abscissa of absolute convergence is
$-\infty$.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018 version), Chapter 16,
§4, Examples 1 and 2, pp. 202–203 (not read; unverified). -/
public theorem geometric_dirichlet_series_extreme_abscissae :
    let f (n : ℕ) := (2 : ℂ)^n
    let g (n : ℕ) := (1/2 : ℂ)^n
    (∀ s, Tendsto (fun n ↦ ‖LSeries.term f s n‖) atTop atTop) ∧
      (∀ s, LSeriesSummable g s) ∧ LSeries.abscissaOfAbsConv f = ⊤ ∧
      LSeries.abscissaOfAbsConv g = ⊥ := by
  intro f g
  have hf (s : ℂ) : Tendsto (fun n ↦ ‖LSeries.term f s n‖) atTop atTop := by
    have z := (decay s.re).tendsto_atTop_zero
    have inv : Tendsto (fun n : ℕ ↦ ((n : ℝ)^s.re * (1/2 : ℝ)^n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨z, by
        filter_upwards [eventually_gt_atTop 0] with n hn
        change 0 < (n:ℝ)^s.re * (1/2 : ℝ)^n; positivity⟩)
    apply inv.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    rw [LSeries.norm_term_eq,ite_eq_right hn.ne']; simp [f,div_eq_mul_inv,mul_comm]
  have hg (s : ℂ) : LSeriesSummable g s := by
    apply (decay (-s.re)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [LSeries.norm_term_eq,ite_eq_right hn]
    simp [g,Real.rpow_neg (by positivity : (0:ℝ)≤n),div_eq_mul_inv,mul_comm]
  refine ⟨hf,hg,?_,?_⟩
  · unfold LSeries.abscissaOfAbsConv; apply le_antisymm le_top; apply le_sInf
    rintro _ ⟨r, hr, rfl⟩
    exact ((not_tendsto_nhds_of_tendsto_atTop (hf r) 0) hr.norm.tendsto_atTop_zero).elim
  · unfold LSeries.abscissaOfAbsConv; simp only [hg,Set.ofPred_true,Set.image_univ]
    apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro y; apply lt_of_le_of_lt (sInf_le (Set.mem_range_self (f := Real.toEReal) (y-1)))
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

end MathlibExt.NumberTheory
