/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SwitchGroups
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform first-exposure scales

With two fixed families of size `⌈√m⌉`, the union-bound failure tends to zero and the collision
budget permits two groups separated by a fixed multiple of `√m`. All constants depend only on
the petal-size bound and the reservoir separation fraction.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset Filter

/-- With fixed `k,δ > 0` and families of size `p = ⌈√m⌉`, for all large `m` the separation loss
is at most `1/16` and a label gap of at least `g √m` is available in the first-exposure collision
budget for a constant `g > 0`. -/
public theorem first_exposure_scales (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      let p := ⌈Real.sqrt m⌉₊
      let t := ⌈2 * g * Real.sqrt m⌉₊
      0 < t ∧ g * Real.sqrt m + 1 ≤ t ∧
      (p : ℝ) ^ 2 * Real.exp (-(δ ^ 2 * (2 * m)) / 16) ≤ 1 / 16 ∧
      3 * (t : ℝ) * (p + 160 * (p : ℝ) ^ 2 / Real.sqrt (δ * m / (2 * k))) ≤ ((p : ℝ) / 2) ^ 2 := by
  let A := Real.sqrt (δ / (2 * k))
  have hA : 0 < A := by dsimp only [A]; positivity
  let C := 2 + 640 / A
  have hC : 0 < C := by dsimp only [C]; positivity
  let g := 1 / (100 * C)
  have hg : 0 < g := by dsimp only [g]; positivity
  refine ⟨g,hg,?_⟩
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (δ ^ 2 / 8) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (1/g), hroot.eventually_ge_atTop 1,
    hdec.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/64 by norm_num))] with m h1 h2 h3
  let z := Real.sqrt m
  let p := ⌈z⌉₊
  let t := ⌈2*g*z⌉₊
  have hz1 : 1 ≤ z := h2
  have hz : 0 < z := by linarith
  have hgz : 1 ≤ g*z := by linarith only [(div_le_iff₀ hg).mp (show 1/g ≤ z from h1)]
  have hsq : z^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : z ≤ p := Nat.le_ceil _
  have hp2 : (p : ℝ) ≤ 2*z := by
    have hh : (p : ℝ) < z+1 := Nat.ceil_lt_add_one hz.le
    linarith only [hh,hz1]
  have t' : 2*g*z ≤ (t : ℝ) := Nat.le_ceil _
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have ht3 : (t : ℝ) ≤ 3*g*z := by
    have hh : (t : ℝ) < 2*g*z + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,hgz]
  refine ⟨ht, by linarith only [t',hgz], ?_, ?_⟩
  · change (p : ℝ)^2 * _ ≤ _
    have he : -(δ^2 * (2 * (m : ℝ))) / 16 = -(δ^2/8) * m := by ring
    rw [he]
    change (m : ℝ)^(1 : ℝ) * Real.exp _ < 1/64 at h3
    rw [Real.rpow_one] at h3
    have hp4 : (p : ℝ)^2 ≤ 4 * m := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hp2 2
      nlinarith only [hh,hsq]
    linarith only [h3, mul_le_mul_of_nonneg_right hp4 (Real.exp_pos (-(δ^2/8) * m)).le]
  · have hden : Real.sqrt (δ * m / (2*k)) = A*z := by
      rw [show δ * m / (2*(k : ℝ)) = δ / (2*k) * m by ring, Real.sqrt_mul (by positivity)]
    have hcost : (p : ℝ) + 160 * (p : ℝ)^2 / (A*z) ≤ C*z := by
      dsimp only [C]
      apply le_of_mul_le_mul_right (a := A*z) _ (mul_pos hA hz)
      rw [add_mul, div_mul_cancel₀ _ (mul_pos hA hz).ne']
      have he : (2 + 640/A) * z * (A*z) = 2*z*(A*z) + 640*z^2 := by field_simp
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_right hp2 (mul_pos hA hz).le,
        pow_le_pow_left₀ (Nat.cast_nonneg _) hp2 2]
    change 3 * (t : ℝ) * ((p : ℝ) + _) ≤ ((p : ℝ)/2)^2
    rw [hden]
    calc
      _ ≤ 3 * (3*g*z) * (C*z) :=
        mul_le_mul (by linarith only [ht3]) hcost (by positivity) (by positivity)
      _ ≤ (z/2)^2 := by
        dsimp only [g]
        field_simp
        nlinarith only [sq_nonneg z]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hp]) 2

end MathlibExt.GraphTheory.RamseyInducedSizes
