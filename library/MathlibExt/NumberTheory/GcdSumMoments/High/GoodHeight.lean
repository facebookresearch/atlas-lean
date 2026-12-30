/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq

/-!
# Horizontal bounds at a common height

For natural numbers `k,p` and every sufficiently large real `w`, there exists a height
`w^(k+4) < Y < 2 w^(k+4)` at which `w^σ |ζ(σ+it)|^p ≤ |σ+it|` for both `t = ±Y` and
every `1/2 ≤ σ ≤ k+2`. The two extra powers of the cutoff absorb the zeta bound.
-/

namespace MetaMathlibExt

open Filter Real
open Complex (I)

/-- **A common height for two horizontal segments.** For any natural numbers $k,p$ and
all sufficiently large real $w$, there exists $w^{k+4}<Y<2w^{k+4}$ such that for $t=\pm Y$
and every $1/2\le\sigma\le k+2$ one has
$w^\sigma |\zeta(\sigma+it)|^p\le|\sigma+it|$. -/
public theorem eventually_exists_zeta_height (k p : ℕ) :
    ∀ᶠ w : ℝ in atTop, ∃ Y ∈ Set.Ioo (w ^ (k + 4)) (2 * w ^ (k + 4)),
      ∀ t : ℝ, |t| = Y → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ (k : ℝ) + 2 →
        w ^ σ * ‖riemannZeta (σ + t * I)‖ ^ p ≤ ‖(σ : ℂ) + t * I‖ := by
  obtain ⟨C, U₀, hC⟩ := exists_riemannZeta_norm_le_exp_loglog_sq
  have hU := tendsto_pow_atTop (α := ℝ) (show k + 4 ≠ 0 by omega)
  have hl := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).const_mul_left
    ((p : ℝ) * C)).comp_tendsto (tendsto_log_atTop.comp hU)
  filter_upwards [eventually_ge_atTop 1, hU.eventually (eventually_ge_atTop U₀),
    hl.def (show 0 < 1 / ((k + 4 : ℕ) : ℝ) by positivity)] with w hw hu h
  have hw₀ := zero_lt_one.trans_le hw
  let U := w ^ (k + 4)
  change U₀ ≤ U at hu
  have hlog : 0 ≤ log U := log_nonneg (one_le_pow₀ hw)
  change ‖p * C * log (log U) ^ (2 : ℝ)‖ ≤ 1 / ((k + 4 : ℕ) : ℝ) * ‖log U ^ (1 : ℝ)‖ at h
  rw [rpow_two, rpow_one, Real.norm_of_nonneg hlog] at h
  have he : exp (C * log (log U) ^ 2) ^ p ≤ w := by
    rw [← Real.exp_nat_mul, ← mul_assoc, ← le_log_iff_exp_le hw₀]
    apply (le_trans (le_abs_self _) h).trans
    rw [show log U = ((k + 4 : ℕ) : ℝ) * log w from log_pow _ _]
    exact le_of_eq (by field_simp)
  obtain ⟨Y, hY, hσ⟩ := hC U hu
  refine ⟨Y, hY, fun t ht σ hs hs' => ?_⟩
  have hz : ‖riemannZeta (σ + t * I)‖ ≤ exp (C * log (log U) ^ 2) := by
    rcases le_total 0 t with ht' | ht'
    · rw [abs_of_nonneg ht'] at ht
      rw [ht]
      exact (hσ σ hs).1
    · rw [abs_of_nonpos ht'] at ht
      simpa [← ht, sub_eq_add_neg] using (hσ σ hs).2
  calc
    _ ≤ w ^ ((k : ℝ) + 2) * w :=
      mul_le_mul (rpow_le_rpow_of_exponent_le hw hs') ((pow_le_pow_left₀
        (norm_nonneg _) hz p).trans he) (by positivity) (by positivity)
    _ = w ^ (k + 3) := by rw [pow_succ w (k + 2), ← rpow_natCast w (k + 2)]; push_cast; rfl
    _ ≤ U := pow_le_pow_right₀ hw (by omega)
    _ ≤ |t| := ht.symm ▸ hY.1.le
    _ ≤ _ := by simpa using Complex.abs_im_le_norm ((σ : ℂ) + t * I)

end MetaMathlibExt
