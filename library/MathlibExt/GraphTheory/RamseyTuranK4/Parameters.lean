/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic dimension and discretization budget

With dimension the integer part of $\log n/(2\log\log n)$, the coordinate cells leave a
factor of at least four times the dimension in the vertex budget.
-/

open Real Filter

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem four_mul_le_pow (h : ℕ) : 4 * h ≤ 4 ^ h := by
  induction h with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [pow_succ]; omega

private theorem cells_fit {n h : ℕ} (hh : 0 < h) {x y : ℝ} (hx : exp x = n) (hy : exp y = x)
    (hy₂ : 2 ≤ y) (hd : 2 * (h : ℝ) * y ≤ x) : 4 * h * (2 * h ^ 2 + 1) ^ h ≤ n := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hx₄ : 4 * (h : ℝ) ≤ x := by nlinarith only [hd, mul_le_mul_of_nonneg_left hy₂ hh₀]
  have hbase : 4 * (2 * (h : ℝ) ^ 2 + 1) ≤ x ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hx₄ 2, pow_le_pow_left₀ zero_le_one hh' 2]
  have hxpow : (x ^ 2) ^ h ≤ n := by
    calc
      _ = exp (2 * (h : ℝ) * y) := by
        rw [← hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ exp x := Real.exp_le_exp.mpr hd
      _ = _ := hx
  have hmul : (4 : ℝ) * h ≤ 4 ^ h := by exact_mod_cast four_mul_le_pow h
  exact_mod_cast (calc
    4 * (h : ℝ) * (2 * (h : ℝ) ^ 2 + 1) ^ h ≤ _ :=
      mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 * (h : ℝ) ^ 2 + 1) ^ h)
    _ = (4 * (2 * (h : ℝ) ^ 2 + 1)) ^ h := (mul_pow ..).symm
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hbase h).trans hxpow)

private theorem coefficient_le {x y : ℝ} {h : ℕ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hl : x ≤ 4 * (h : ℝ) * y) :
    64 * y / √h ≤ 128 * (y ^ (3 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
  have hr : √x ≤ 2 * √y * √h := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt (Nat.cast_nonneg h)]
    linarith only [hl]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr hy.le]

/-- **Parameters for the critical-density construction.** For all sufficiently large integers
$n$, put $m=\lfloor n/2\rfloor$. There exist a positive dimension $h$, a distance parameter
$4/h\le\mu\le1/4$, and $0<\delta\le1/40$ such that the cell count $(2h^2+1)^h$ is at most
$\delta m$, both $4\mu\sqrt h$ and $\exp(-\mu h/4)$ are at most $\delta$, and $\delta$ is
at most $128(\log\log n)^{3/2}/\sqrt{\log n}$. -/
public theorem eventually_parameters : ∀ᶠ n : ℕ in atTop, ∃ (h : ℕ) (μ δ : ℝ),
    0 < h ∧ 4 / (h : ℝ) ≤ μ ∧ μ ≤ 1 / 4 ∧ 0 < δ ∧ δ ≤ 1 / 40 ∧
    4 * μ * √h ≤ δ ∧ exp (-μ * h / 4) ≤ δ ∧
    ((2 * h ^ 2 + 1) ^ h : ℕ) ≤ δ * (n / 2 : ℕ) ∧
    δ ≤ 128 * ((log (log n)) ^ (3 / 2 : ℝ) / (log n) ^ (1 / 2 : ℝ)) := by
  have htop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htop
  have hrate := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp htop
  filter_upwards [eventually_ge_atTop (2 : ℕ), htop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp htop).eventually_ge_atTop 2,
    hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hrate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5120))] with n hn hx hy hxy hsmall
  let x := log (n : ℝ)
  let y := log x
  let h := ⌊x / (2 * y)⌋₊
  let μ := 8 * y / h
  let δ := 64 * y / √h
  change 1 ≤ x at hx
  change 2 ≤ y at hy
  change y / x < 1 / 4 at hxy
  change y ^ (3 / 2 : ℝ) / x ^ (1 / 2 : ℝ) < 1 / 5120 at hsmall
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have hy₂ : 0 < 2 * y := by positivity
  have hxy' := (div_lt_iff₀ hx₀).mp hxy
  have hh : 1 ≤ h := Nat.le_floor ((le_div_iff₀ hy₂).mpr (by norm_num; linarith))
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) < h := by linarith
  have hup : 2 * (h : ℝ) * y ≤ x := by
    have hfloor := (le_div_iff₀ hy₂).mp (Nat.floor_le (div_nonneg hx₀.le hy₂.le))
    change (h : ℝ) * (2 * y) ≤ x at hfloor
    linarith
  have hlow : x ≤ 4 * (h : ℝ) * y := by
    have hf := (div_lt_iff₀ hy₂).mp (Nat.lt_floor_add_one (x / (2 * y)))
    change x < ((h : ℝ) + 1) * (2 * y) at hf
    nlinarith only [hf, mul_le_mul_of_nonneg_right hh' hy₀.le]
  have hroot := Real.sq_sqrt hh₀.le
  have hroot₁ : 1 ≤ √h := by nlinarith [Real.sqrt_nonneg (h : ℝ)]
  have hroot₀ : 0 < √h := by positivity
  have hex : exp x = n := Real.exp_log (by exact_mod_cast (by omega : 0 < n))
  have hey : exp y = x := Real.exp_log hx₀
  have fit := cells_fit (h := h) (n := n) hh hex hey hy hup
  have hc := coefficient_le hx₀ hy₀ hh hlow
  change δ ≤ _ at hc
  have hδ : 0 < δ := div_pos (by positivity) hroot₀
  have hδ₁ : δ ≤ 1 / 40 := by linarith only [hc, hsmall]
  have hμ : 0 < μ := div_pos (by positivity) hh₀
  have hμcap : 4 * μ * √h ≤ δ := by
    dsimp only [μ, δ]
    apply (le_div_iff₀ hroot₀).mpr
    calc
      _ = 32 * y := by field_simp; nlinarith only [hroot]
      _ ≤ _ := by linarith
  have hμhi : μ ≤ 1 / 4 := by
    nlinarith only [hδ₁, hμcap, mul_le_mul_of_nonneg_left hroot₁ hμ.le]
  have hδlo : 1 / (h : ℝ) ≤ δ := by
    apply (div_le_div_iff₀ hh₀ hroot₀).mpr
    have hhroot : √h ≤ (h : ℝ) := by
      nlinarith only [hroot, mul_le_mul_of_nonneg_left hroot₁ hroot₀.le]
    nlinarith only [hhroot, mul_le_mul_of_nonneg_right hy hh₀.le]
  refine ⟨h, μ, δ, hh, div_le_div_of_nonneg_right (by linarith : 4 ≤ 8 * y) hh₀.le,
    hμhi, hδ, hδ₁, hμcap, ?_, ?_, hc⟩
  · have hx_h : (h : ℝ) ≤ x := by nlinarith only [hup, mul_le_mul_of_nonneg_left hy hh₀.le, hh₀]
    calc
      exp (-μ * h / 4) = exp (-2 * y) := by congr 1; dsimp [μ]; field_simp; ring
      _ ≤ exp (-y) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / x := by rw [exp_neg, hey, one_div]
      _ ≤ 1 / (h : ℝ) := one_div_le_one_div_of_le hh₀ hx_h
      _ ≤ δ := hδlo
  · let M := (2 * h ^ 2 + 1) ^ h
    have hfit : 4 * (h * M) ≤ n := by simpa only [M, Nat.mul_assoc] using fit
    have hn₃ : n ≤ 3 * (n / 2) := by omega
    have hfit' : h * M ≤ n / 2 := by omega
    have hratio : (M : ℝ) ≤ (1 / (h : ℝ)) * (n / 2 : ℕ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hh₀, mul_comm]
      exact_mod_cast hfit'
    exact hratio.trans (mul_le_mul_of_nonneg_right hδlo (Nat.cast_nonneg _))

end MathlibExt.GraphTheory.RamseyTuranK4
