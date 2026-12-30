/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Remainder

/-!
# Cutoff scales for increasing totient chains
-/

@[expose] public section

open Filter Real

namespace MathlibExt.NumberTheory.TotientChains

private theorem log_cutoff {D : ℕ} (hD : 2 ≤ D) {L : ℝ} (hL : 1 ≤ Real.log L)
    (hDL : (D : ℝ) ≤ L ^ 4) :
    Real.log ((cutoff D : ℝ) ^ 10) ≤ 5000 * Real.log L ^ 2 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlD := Real.log_le_log hD0 hDL
  rw [Real.log_pow] at hlD
  push_cast at hlD
  have hlg : (Nat.log 2 D : ℝ) ≤ 8 * Real.log L := by
    have hp : (2 : ℝ) ^ (Nat.log 2 D) ≤ D := by
      exact_mod_cast Nat.pow_log_le_self 2 (show D ≠ 0 by omega)
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 D))]
  have hld0 : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  rw [cutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [mul_le_mul hlg hlD hld0 (by linarith : 0 ≤ 8 * Real.log L)]

/-- For `δ > 0` and all sufficiently large `u`, there is `D ≥ 2` with
`(cutoff D)^10 ≤ u` and `40 u (1 + log (2 u)) ≤ D δ u / log u`. -/
theorem cutoff_exists (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u : ℕ in atTop, ∃ D : ℕ, 2 ≤ D ∧ cutoff D ^ 10 ≤ u ∧
    20 * (((2 * u : ℕ) : ℝ) * (1 + Real.log (2 * u : ℕ))) ≤
      D * (δ * u / Real.log u) := by
  have hlog : ∀ᶠ L : ℝ in atTop, 5000 * Real.log L ^ 2 ≤ L := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show (0 : ℝ) < 1 / 5000 by norm_num), eventually_ge_atTop (0 : ℝ)] with L h hL
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hL,
      abs_of_nonneg (sq_nonneg (Real.log L))] at h
    linarith
  have ht : Tendsto (fun u : ℕ => Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hlog, ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (120 / δ), (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with u hlogu hu hδu hlog2 hu1
  let L := Real.log u
  change 2 ≤ L at hu
  change 120 / δ ≤ L at hδu
  change 1 ≤ Real.log L at hlog2
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
  have hL : 0 < L := by linarith
  let D := ⌈L ^ 3⌉₊
  have hD1 : L ^ 3 ≤ D := Nat.le_ceil _
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := by linarith [pow_le_pow_left₀ (by norm_num) hu 3]
    exact_mod_cast this
  have hD4 : (D : ℝ) ≤ L ^ 4 := by
    have hlt : (D : ℝ) < L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ L ^ 3)]
  refine ⟨D, hD2, ?_, ?_⟩
  · have hc := (log_cutoff hD2 hlog2 hD4).trans hlogu
    have hp : (0 : ℝ) < cutoff D := by unfold cutoff; positivity
    exact_mod_cast (Real.log_le_log_iff (by positivity) hu0).mp hc
  · push_cast
    rw [Real.log_mul (by norm_num) hu0.ne', ← mul_div_assoc, le_div_iff₀ hL]
    have hh : 1 + (Real.log 2 + L) ≤ 3 * L := by linarith [Real.log_two_lt_d9]
    have hd : 120 ≤ L * δ := (div_le_iff₀ hδ).mp hδu
    calc 20 * (2 * u * (1 + (Real.log 2 + L))) * L ≤ 20 * (2 * u * (3 * L)) * L := by gcongr
      _ = 120 * (u * L ^ 2) := by ring
      _ ≤ L * δ * (u * L ^ 2) := by gcongr
      _ = L ^ 3 * (δ * u) := by ring
      _ ≤ D * (δ * u) := by gcongr

end MathlibExt.NumberTheory.TotientChains
