/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.CoverIntegral
import MathlibExt.NumberTheory.ShiftedZetaMoments.UniformCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integrating the product of shifted zeta powers

For nonnegative weights the product on the critical line is continuous in the height,
including at zeros. Under the Riemann hypothesis, for sufficiently large `T` and shifts of
absolute value at most `T/2`, the cover gives an integral estimate on `[T,2T]` in terms
of a uniform bound on exponentiated finite sums of prime costs at `log T`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Filter

variable {m : ℕ} {β : Fin m → ℝ}

/-- For real shifts and nonnegative real weights, the product of zeta powers is
continuous on the whole critical line, by `differentiableAt_riemannZeta` away from
the pole and `ContinuousAt.rpow_const` with nonnegative exponent. -/
theorem continuous_weight (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) : Continuous (weight β α) := by
  apply continuous_finsetProd
  intro k _
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let s : ℝ → ℂ := fun t => 1 / 2 + ((t + α k : ℝ) : ℂ) * I
  have hs : s t ≠ 1 := by
    intro h
    apply_fun re at h
    norm_num [s] at h
  have he : ContinuousAt (fun t => riemannZeta (s t)) t :=
    (differentiableAt_riemannZeta hs).continuousAt.comp (by unfold s; fun_prop)
  exact he.norm.rpow_const (.inr (mul_nonneg (by norm_num) (hβ k)))

/-- Under RH, for fixed nonnegative weights there is a positive constant `C` such
that for all sufficiently large `T`, all shifts of absolute value at most `T/2` and
every real upper bound `R` on exponentiated finite sums of the prime costs at `log T`,
the integral over `[T,2T]` of the shifted product is at most `C T R`. -/
theorem integral_weight (rh : RiemannHypothesis) (hβ : ∀ k, 0 ≤ β k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ α : Fin m → ℝ, (∀ k, |α k| ≤ T / 2) →
      ∀ R : ℝ, (∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost β α (Real.log T) p) ≤ R) →
      (∫ t in T..2 * T, weight β α t) ≤ C * T * R := by
  obtain ⟨D, hD, hd⟩ := exists_block_bound rh hβ
  obtain ⟨B, _, hB⟩ := exists_small_block_bound hβ
  let a := 512 * (∑ k, β k) ^ 2 * Real.exp (2 * (1024 * D + 2))
  obtain ⟨b, hb⟩ := exists_nat_gt (max 4 a)
  have hb₄ : 4 ≤ b := by exact_mod_cast ((le_max_left _ _).trans hb.le : (4 : ℝ) ≤ b)
  have hb' : 0 < b := by omega
  have hc : a ≤ (b : ℝ) ^ 2 := ((le_max_right _ _).trans hb.le).trans
    (le_self_pow₀ (by exact_mod_cast hb') (by decide))
  let V := Real.exp (64 * D * (b : ℝ) ^ 4) + ∑' j : ℕ, Real.exp (-j)
  have hv : 0 < V := by unfold V; positivity
  refine ⟨V * Real.exp (B + 4) * 5, by positivity, ?_⟩
  filter_upwards [hd, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (128 * (b : ℝ) ^ 4))]
    with T ht hT hl
  have hL := Real.log_pos hT
  obtain ⟨J, hJ, hJ'⟩ := exists_last_level hb' hl
  intro α hα R hr
  obtain ⟨hcont, hint⟩ := integral_layerCover hβ hb₄ hT hD hc hr J B
  refine le_trans (intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T)
    ((continuous_weight hβ α).intervalIntegrable _ _) (hcont.intervalIntegrable _ _) ?_)
    (hint.trans_eq ?_)
  · intro t ht'
    refine le_layerCover hb' hL ?_ ?_
    · intro i hi
      exact ht α hα t ht' _ (hJ.trans (level_antitone hb' hL hi)) (level_le hb' hL i)
    · exact fun i _ => hB α _ _ t (level_pos hb' hL i) hJ'.le
  · unfold V
    ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
