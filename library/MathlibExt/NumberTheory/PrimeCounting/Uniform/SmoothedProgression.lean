/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.ShiftedIntegral
public import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformStrip

/-!
# The smoothed von Mangoldt sum in a progression

The first Riesz integral of the series splits as the integral of the
regular part and a multiple of the pole integral. The same bound on the
regular part controls the absolute series at the initial abscissa.
-/

open Complex DirichletCharacter PerronKernel
open scoped LSeries.notation
noncomputable section

namespace ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q] {r : ZMod q} {c d M T x : ℝ}

private lemma residue_le_one (q : ℕ) [NeZero q] : ‖(q.totient : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_natCast]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)

private lemma series_le (hr : IsUnit r) (hc : 1 < c) (hm : ‖LFunctionResidueClassAux r c‖ ≤ M) :
    ‖LSeries ↗(residueClass r) c‖ ≤ M + 1 / (c - 1) := by
  have h : LSeries ↗(residueClass r) c = LFunctionResidueClassAux r c +
      (q.totient : ℂ)⁻¹ / (c - 1) := by
    rw [eqOn_LFunctionResidueClassAux hr (show 1 < (c : ℂ).re from hc), sub_add_cancel]
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add hm ?_)
  rw [norm_div, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hc)]
  exact div_le_div_of_nonneg_right (residue_le_one q) (by linarith)

private lemma vertical_split (hr : IsUnit r) (hx : 0 < x) (hc : 1 < c) (T : ℝ) :
    vertical (fun s ↦ LSeries ↗(residueClass r) s * riesz x s) c T =
      vertical (fun s ↦ LFunctionResidueClassAux r s * riesz x s) c T +
        (q.totient : ℂ)⁻¹ * vertical (fun s ↦ (s - 1)⁻¹ * riesz x s) c T := by
  let z := fun t : ℝ ↦ (c : ℂ) + t * I
  have hz : Continuous z := by unfold z; fun_prop
  have h (t : ℝ) : 1 < (z t).re := by simpa [z] using hc
  have hn (t : ℝ) : z t - 1 ≠ 0 := by
    intro e
    exact (h t).ne (by rw [sub_eq_zero.mp e, one_re])
  have hk := continuous_riesz_line hx (show 0 < c by linarith)
  have h₁ : Continuous fun t ↦ LFunctionResidueClassAux r (z t) * riesz x (z t) :=
    ((continuousOn_LFunctionResidueClassAux r).comp_continuous hz (fun t ↦ (h t).le)).mul hk
  have h₂ : Continuous fun t ↦ (q.totient : ℂ)⁻¹ * ((z t - 1)⁻¹ * riesz x (z t)) :=
    continuous_const.mul (((hz.sub continuous_const).inv₀ hn).mul hk)
  unfold vertical
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [eqOn_LFunctionResidueClassAux hr (h t)]
  dsimp [z]
  ring

/-- Let $r$ be a unit class modulo $q>0$, $x ≥ 1$, $1/2 ≤ d ≤ c ≤ 2$, $c>1$, $T ≥ 4$, and $M ≥
0$. On $d ≤ \Re s ≤ c$, $|\Im s| ≤ T$, suppose every pole-removed $L$-function of level $q$ is
nonzero with logarithmic derivative bounded in norm by $M$. Then the normalized first mean of
the von Mangoldt function in $r$ differs from $x/(2φ(q))$ by at most $(M+1/(c-1))12x^c/T+2π M
x^d+8M x^c/T^2+12x^c/T+2π$. -/
public theorem smoothed_progression (hr : IsUnit r) (hx : 1 ≤ x) (hd : 1 / 2 ≤ d)
    (hdc : d ≤ c) (hc : 1 < c) (hu : c ≤ 2) (hT : 4 ≤ T) (hm : 0 ≤ M)
    (hL : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), |s.im| ≤ T → d ≤ s.re → s.re ≤ c →
      χ.regularL s ≠ 0 ∧ ‖logDeriv χ.regularL s‖ ≤ M) :
    |firstMean (residueClass r) x - x / (2 * q.totient)| ≤
      (M + 1 / (c - 1)) * (12 * x ^ c / T) + (2 * M * x ^ d * Real.pi + 8 * M * x ^ c / T^2)
        + (12 * x ^ c / T + 2 * Real.pi) := by
  have hp : 0 < x := by linarith
  have ht : 0 < T := by linarith
  have hF (s : ℂ) (ht' : |s.im| ≤ T) (hd' : d ≤ s.re) (hu' : s.re ≤ c) :=
    differentiableAt_norm_aux_le hr (fun χ ↦ hL χ s ht' hd' hu')
  have hf := series_le hr hc (hF c (by simp [ht.le]) hdc le_rfl).2
  have hs : LSeriesSummable ↗(residueClass r) c :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one r).trans_lt (by rw [ofReal_re]; exact_mod_cast hc))
  have herr := (smoothed_series hp (by linarith : 0 < c) hu hT (residueClass_nonneg r)
    (residueClass_apply_zero r) hs).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [vertical_split hr hp hc] at herr
  have hreg := shift_riesz hx hd hdc hu hT hm hF
  let v := vertical (fun s ↦ (s - 1)⁻¹ * riesz x s) c T
  let w := vertical (fun s ↦ LFunctionResidueClassAux r s * riesz x s) c T
  let u := 2 * Real.pi * (firstMean (residueClass r) x : ℂ)
  let a := (q.totient : ℂ)⁻¹
  have hpole : ‖a * (v - Real.pi * x)‖ ≤ 12 * x ^ c / T + 2 * Real.pi := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (residue_le_one q)).trans (pole_riesz hx hc hu hT)
  have e : (2 * Real.pi * (firstMean (residueClass r) x - x / (2 * q.totient)) : ℝ) =
      w - (w + a * v - u) + a * (v - Real.pi * x) := by
    unfold a u
    push_cast
    ring
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])) ?_
  nth_rw 1 [← abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [← abs_mul, ← Real.norm_eq_abs,
    ← norm_real, e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hpole)
  rw [add_comm]
  exact add_le_add herr hreg

end ArithmeticFunction.vonMangoldt
