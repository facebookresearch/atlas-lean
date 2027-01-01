/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Integer scales shared by the possible reservoir and petal sizes

A common multiple of every petal size up to 65 fixes the number of augmented vertices. An
integer deletion scale can be doubled when the reservoir is doubled without changing constants.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter

/-- A deletion `m` between `⌊pn⌋` and twice this integer has root between `√(p/2)√n` and
`√(2p)√n`, when `pn ≥ 2` and `p > 0`. -/
public theorem deletion_roots {n m : ℕ} {p : ℝ} (hp : 0 < p) (hlarge : 2 ≤ p * n)
    (hm : ⌊p * n⌋₊ ≤ m) (hm' : m ≤ 2 * ⌊p * n⌋₊) :
    Real.sqrt (p / 2) * Real.sqrt n ≤ Real.sqrt m ∧
      Real.sqrt m ≤ Real.sqrt (2 * p) * Real.sqrt n := by
  have hlo := Nat.lt_floor_add_one (p * (n : ℝ))
  have hhi := Nat.floor_le (show 0 ≤ p * (n : ℝ) by positivity)
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  constructor
  · apply Real.sqrt_le_sqrt
    linarith only [hlo,hlarge,(Nat.cast_le.mpr hm : (⌊p*n⌋₊ : ℝ) ≤ m)]
  · apply Real.sqrt_le_sqrt
    have h : (m : ℝ) ≤ 2 * (⌊p*n⌋₊ : ℝ) := by exact_mod_cast hm'
    linarith only [hhi,h]

/-- For `v ≥ 2·65!` there is a common vertex count `h` so that for every `1 ≤ k ≤ 65`,
`h = k z` with a positive integer `z` between `v/130` and `v`. -/
public theorem rounded_petal_vertices (v : ℝ) (hv : 2 * (65).factorial ≤ v) :
    ∃ h : ℕ, ∀ k : ℕ, 0 < k → k ≤ 65 → ∃ z > 0, k * z = h ∧ v / 130 ≤ z ∧ (z : ℝ) ≤ v := by
  let K := (65).factorial
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let a := ⌊v / K⌋₊
  have hv' : 2*(K : ℝ) ≤ v := hv
  have half (x y : ℝ) (h : 2 * x ≤ y) : y / 2 ≤ y - x := by linarith only [h]
  have hl : v / K < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (a : ℝ) ≤ v / K := Nat.floor_le (div_nonneg (by linarith) hK.le)
  have hh₁ : v/2 ≤ ((K*a : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have h' := (div_lt_iff₀ hK).mp hl
    rw [add_mul, one_mul, mul_comm (a : ℝ)] at h'
    exact (half _ _ hv').trans ((sub_lt_iff_lt_add.mpr h').le)
  have hh₂ : ((K*a : ℕ) : ℝ) ≤ v := by
    rw [Nat.cast_mul]; linarith only [(le_div_iff₀ hK).mp hu]
  refine ⟨K*a,fun k hk hk' => ?_⟩
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hk hk'
  change K = k*b at hb
  let z := b*a
  have he : k*z = K*a := by rw [hb,Nat.mul_assoc]
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_mul] at he'
  have hz0 := Nat.cast_nonneg (α := ℝ) z
  have hlow := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk') hz0
  have htop := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) hz0
  have hL : v / 2 ≤ 65 * (z : ℝ) := hh₁.trans ((le_of_eq he'.symm).trans hlow)
  have hU : (z : ℝ) ≤ v := (one_mul (z : ℝ)) ▸ htop.trans ((le_of_eq he').trans hh₂)
  have hpositive : 0 < (z : ℝ) := by linarith only [hL,hv',hK]
  exact ⟨z,Nat.cast_pos.mp hpositive,he,by linarith only [hL],hU⟩

/-- The `n^(3/4)` matching covers any fixed bin loss and the square-root-sized sampling
budget, uniformly for all `m ≤ n`. -/
public theorem eventually_population_budget (q : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
    (2 * q * (2 * ⌈Real.sqrt m⌉₊ * (65 ^ 2 + 1)) : ℕ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (8*(q : ℝ)*(65^2+1)), eventually_ge_atTop 1] with
    n h hn m hm
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hm)
  have hs₁ : 1 ≤ Real.sqrt n := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)
  have hceil : (⌈Real.sqrt m⌉₊ : ℝ) ≤ 2*Real.sqrt n := by
    linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg (m : ℝ)),hs,hs₁]
  change 8*(q : ℝ)*(65^2+1) ≤ (n : ℝ)^(1/4 : ℝ) at h
  have h₁ := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ 4*q*(65^2+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n : ℝ))
  have he : (n : ℝ)^(3/4 : ℝ) = (n : ℝ)^(1/4 : ℝ)*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn']; norm_num
  rw [he]
  push_cast
  linarith only [h₁,h₂]

end MathlibExt.GraphTheory.RamseyInducedSizes
