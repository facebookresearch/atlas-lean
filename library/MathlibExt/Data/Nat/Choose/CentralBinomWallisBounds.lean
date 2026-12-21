/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Wallis-type bounds for central binomial coefficients

For every `n`, `2 · 16ⁿ < C(2n, n)² (2n + 1) π` and `C(2n, n)² (4n + 1) π < 4 · 16ⁿ`, i.e.
`4ⁿ / √(π (n + 1/2)) < C(2n, n) < 4ⁿ / √(π (n + 1/4))`. Both bounds come from Wallis' product:
the ratio `C(2n,n)² (2n+1) π / (2 · 16ⁿ)` is expressed through Mathlib's Wallis sequence
`Real.Wallis.W`, which increases strictly to `π / 2`.
-/

@[expose] public section

open Real Real.Wallis Nat Filter Topology

namespace Nat


noncomputable section

private lemma centralBinom_factorial_eq_cast (n : ℕ) :
    (↑(centralBinom n) : ℝ) * (↑(n !) : ℝ) ^ 2 = ↑((2 * n) !) := by
  have h : n ≤ 2 * n := Nat.le_mul_of_pos_left _ (by norm_num)
  have key := Nat.choose_mul_factorial_mul_factorial h
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at key
  have hcast : (↑((centralBinom n) * (n !) * (n !)) : ℝ) = ↑((2 * n) !) :=
    congrArg Nat.cast key
  push_cast at hcast
  linarith [hcast]

private lemma key_identity (n : ℕ) :
    W n * (↑(centralBinom n) : ℝ) ^ 2 * (2 * (↑n : ℝ) + 1) = (16 : ℝ) ^ n := by
  have hcb := centralBinom_factorial_eq_cast n
  have hcb_pos : (0 : ℝ) < (↑(centralBinom n) : ℝ) :=
    Nat.cast_pos.mpr (centralBinom_pos n)
  have hfact_pos : (0 : ℝ) < (↑(n !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  rw [W_eq_factorial_ratio]
  have h16 : (16 : ℝ) ^ n = (2 : ℝ) ^ (4 * n) := by
    rw [show (16 : ℝ) = 2 ^ 4 from by norm_num, ← pow_mul]
  rw [h16]
  have h2nfact_eq : (↑((2 * n) !) : ℝ) = (↑(centralBinom n) : ℝ) * (↑(n !) : ℝ) ^ 2 := hcb.symm
  have h2nfact_pos : (0 : ℝ) < (↑((2 * n) !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  nlinarith [h2nfact_eq, sq_nonneg ((↑(n !) : ℝ)), sq_nonneg ((↑(centralBinom n) : ℝ)),
             sq_nonneg ((↑((2 * n) !) : ℝ))]

private lemma W_lt_pi_div_two (n : ℕ) : W n < π / 2 := by
  have hW := W_pos n
  have h1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (↑n : ℝ) + 3 := by positivity
  have hfac : (2 * (↑n : ℝ) + 2) ^ 2 > (2 * ↑n + 1) * (2 * ↑n + 3) := by nlinarith
  have hlt : W n < W (n + 1) := by
    rw [W_succ]
    have heq : (2 * (↑n : ℝ) + 2) / (2 * ↑n + 1) * ((2 * ↑n + 2) / (2 * ↑n + 3)) =
        (2 * (↑n : ℝ) + 2) ^ 2 / ((2 * ↑n + 1) * (2 * ↑n + 3)) := by
      field_simp
    rw [heq]
    have hd : (0 : ℝ) < (2 * (↑n : ℝ) + 1) * (2 * ↑n + 3) := by positivity
    exact lt_mul_of_one_lt_right hW ((one_lt_div hd).mpr hfac)
  linarith [W_le (n + 1)]

private lemma lower_bound (n : ℕ) :
    (2 : ℝ) * (16 : ℝ) ^ n < (↑(centralBinom n) : ℝ) ^ 2 * (2 * (↑n : ℝ) + 1) * π := by
  have hkey := key_identity n
  have hW_lt := W_lt_pi_div_two n
  have hcb_sq_pos : (0 : ℝ) < (↑(centralBinom n) : ℝ) ^ 2 := by
    have := centralBinom_pos n; positivity
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have hprod_pos : (0 : ℝ) < (↑(centralBinom n) : ℝ) ^ 2 * (2 * (↑n : ℝ) + 1) :=
    mul_pos hcb_sq_pos h2n1
  have h_eq : (16 : ℝ) ^ n = W n * ((↑(centralBinom n) : ℝ) ^ 2 * (2 * (↑n : ℝ) + 1)) := by
    linarith
  nlinarith [h_eq, hW_lt, hprod_pos]

private lemma W_lower_mul (n : ℕ) :
    π * (2 * (↑n : ℝ) + 1) ≤ 4 * W n * ((↑n : ℝ) + 1) := by
  have hge := le_W n
  have h2n2 : (0 : ℝ) < 2 * (↑n : ℝ) + 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_right hge
    (show (0 : ℝ) ≤ 2 * (2 * (↑n : ℝ) + 2) from by positivity)
  have hlhs : (2 * (↑n : ℝ) + 1) / (2 * ↑n + 2) * (π / 2) * (2 * (2 * ↑n + 2)) =
      π * (2 * ↑n + 1) := by field_simp
  have hrhs : W n * (2 * (2 * (↑n : ℝ) + 2)) = 4 * W n * (↑n + 1) := by ring
  linarith [hlhs, hrhs]

private lemma ratio_lower (n : ℕ) :
    (4 * (↑n : ℝ) + 1) / (4 * (↑n : ℝ) + 2) ≤
    π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) := by
  have hW := W_pos n
  have hle := W_le n
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have hd1 : (0 : ℝ) < 4 * (↑n : ℝ) + 2 := by positivity
  have hd2 : (0 : ℝ) < 4 * W n * (2 * (↑n : ℝ) + 1) := by positivity
  have h4n1 : (0 : ℝ) ≤ 4 * (↑n : ℝ) + 1 := by positivity
  have hbound : (4 * (↑n : ℝ) + 1) * (4 * W n * (2 * ↑n + 1)) ≤
      π * (4 * ↑n + 1) * (4 * ↑n + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hle
      (show (0 : ℝ) ≤ 4 * (4 * ↑n + 1) * (2 * ↑n + 1) from by positivity)]
  exact (div_le_div_iff₀ hd1 hd2).mpr hbound

private lemma ratio_upper (n : ℕ) :
    π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) ≤
    (4 * (↑n : ℝ) + 1) * ((↑n : ℝ) + 1) / (2 * (↑n : ℝ) + 1) ^ 2 := by
  have hW := W_pos n
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < 4 * W n * (2 * (↑n : ℝ) + 1) := by positivity
  have hd3 : (0 : ℝ) < (2 * (↑n : ℝ) + 1) ^ 2 := by positivity
  have hwlb := W_lower_mul n
  have hbound : π * (4 * (↑n : ℝ) + 1) * (2 * ↑n + 1) ^ 2 ≤
      (4 * ↑n + 1) * (↑n + 1) * (4 * W n * (2 * ↑n + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hwlb
      (show (0 : ℝ) ≤ (4 * ↑n + 1) * (2 * ↑n + 1) from by positivity)]
  exact (div_le_div_iff₀ hd2 hd3).mpr hbound

private lemma tendsto_lower :
    Tendsto (fun n : ℕ => (4 * (↑n : ℝ) + 1) / (4 * (↑n : ℝ) + 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (4 * (↑n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 4 from by norm_num)))
  have h1 : Tendsto (fun n : ℕ => 1 - 1 / (4 * (↑n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  simp only [sub_zero] at h1
  exact h1.congr (fun n => by
    have : (4 : ℝ) * ↑n + 2 ≠ 0 := by positivity
    field_simp; ring)

private lemma tendsto_upper :
    Tendsto (fun n : ℕ => (4 * (↑n : ℝ) + 1) * ((↑n : ℝ) + 1) / (2 * (↑n : ℝ) + 1) ^ 2)
      atTop (𝓝 1) := by
  have hbnd : ∀ n : ℕ, (↑n : ℝ) / (2 * (↑n : ℝ) + 1) ^ 2 ≤ 1 / ((↑n : ℝ) + 1) := by
    intro n
    have h1 : (0 : ℝ) < (2 * (↑n : ℝ) + 1) ^ 2 := by positivity
    have h2 : (0 : ℝ) < (↑n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [sq_nonneg (↑n : ℝ)]
  have h0 : Tendsto (fun n : ℕ => (↑n : ℝ) / (2 * (↑n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have h_ub_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((↑n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact squeeze_zero
      (fun n => div_nonneg (Nat.cast_nonneg _) (by positivity))
      hbnd h_ub_tendsto
  have h1 : Tendsto (fun n : ℕ => 1 + (↑n : ℝ) / (2 * (↑n : ℝ) + 1) ^ 2) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h0
  simp only [add_zero] at h1
  exact h1.congr (fun n => by
    have : (0 : ℝ) < (2 * (↑n : ℝ) + 1) ^ 2 := by positivity
    field_simp; ring)

private lemma ratio_tendsto :
    Tendsto (fun n : ℕ => π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1))) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_lower tendsto_upper
    ratio_lower ratio_upper

private lemma ratio_lt_succ (n : ℕ) :
    π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) <
    π * (4 * (↑(n + 1) : ℝ) + 1) / (4 * W (n + 1) * (2 * (↑(n + 1) : ℝ) + 1)) := by
  have hW := W_pos n
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have h2n3 : (0 : ℝ) < 2 * (↑n : ℝ) + 3 := by positivity
  have h2n2 : (0 : ℝ) < 2 * (↑n : ℝ) + 2 := by positivity
  have hpi : (0 : ℝ) < π := pi_pos
  have hd1 : (0 : ℝ) < 4 * W n * (2 * (↑n : ℝ) + 1) := by positivity
  have hcast : (↑(n + 1) : ℝ) = (↑n : ℝ) + 1 := by push_cast; ring
  rw [hcast, show 2 * ((↑n : ℝ) + 1) + 1 = 2 * ↑n + 3 from by ring,
      show 4 * ((↑n : ℝ) + 1) + 1 = 4 * ↑n + 5 from by ring]
  have hWs : 0 < W (n + 1) := W_pos (n + 1)
  have hd2 : (0 : ℝ) < 4 * W (n + 1) * (2 * (↑n : ℝ) + 3) := by positivity
  have hcross : π * (4 * (↑n : ℝ) + 1) * (4 * W (n + 1) * (2 * ↑n + 3)) <
      π * (4 * ↑n + 5) * (4 * W n * (2 * ↑n + 1)) := by
    rw [W_succ]
    have hfac_eq : W n * ((2 * (↑n : ℝ) + 2) / (2 * ↑n + 1) * ((2 * ↑n + 2) / (2 * ↑n + 3))) =
        W n * (2 * (↑n : ℝ) + 2) ^ 2 / ((2 * ↑n + 1) * (2 * ↑n + 3)) := by
      field_simp
    rw [hfac_eq]
    have key : (4 * (↑n : ℝ) + 1) * (2 * ↑n + 2) ^ 2 < (4 * ↑n + 5) * (2 * ↑n + 1) ^ 2 := by
      nlinarith [sq_nonneg (↑n : ℝ)]
    have hlhs : π * (4 * (↑n : ℝ) + 1) *
        (4 * (W n * (2 * ↑n + 2) ^ 2 / ((2 * ↑n + 1) * (2 * ↑n + 3))) * (2 * ↑n + 3)) =
        4 * π * W n * (4 * ↑n + 1) * (2 * ↑n + 2) ^ 2 / (2 * ↑n + 1) := by
      field_simp
    rw [hlhs]
    have hrhs : π * (4 * (↑n : ℝ) + 5) * (4 * W n * (2 * ↑n + 1)) =
        4 * π * W n * (4 * ↑n + 5) * (2 * ↑n + 1) := by ring
    rw [hrhs, div_lt_iff₀ h2n1]
    nlinarith [key]
  exact (div_lt_div_iff₀ hd1 hd2).mpr hcross

private lemma ratio_le_one (n : ℕ) :
    π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) ≤ 1 := by
  apply ge_of_tendsto ratio_tendsto
  rw [eventually_atTop]
  exact ⟨n, fun m hm => by
    induction hm with
    | refl => exact le_refl _
    | @step k _ ih =>
      exact le_of_lt (lt_of_le_of_lt ih (ratio_lt_succ k))⟩

private lemma upper_bound (n : ℕ) :
    (↑(centralBinom n) : ℝ) ^ 2 * (4 * (↑n : ℝ) + 1) * π < 4 * (16 : ℝ) ^ n := by
  have hkey := key_identity n
  have hW_pos := W_pos n
  have h2n1 : (0 : ℝ) < 2 * (↑n : ℝ) + 1 := by positivity
  have hcb_sq_pos : (0 : ℝ) < (↑(centralBinom n) : ℝ) ^ 2 := by
    have := centralBinom_pos n; positivity
  have hdenom_pos : (0 : ℝ) < 4 * W n * (2 * (↑n : ℝ) + 1) := by positivity
  have hlt_ratio : π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) <
      π * (4 * (↑(n + 1) : ℝ) + 1) / (4 * W (n + 1) * (2 * (↑(n + 1) : ℝ) + 1)) :=
    ratio_lt_succ n
  have hle_ratio : π * (4 * (↑(n + 1) : ℝ) + 1) / (4 * W (n + 1) * (2 * (↑(n + 1) : ℝ) + 1)) ≤ 1 :=
    ratio_le_one (n + 1)
  have hratio_lt_one : π * (4 * (↑n : ℝ) + 1) / (4 * W n * (2 * (↑n : ℝ) + 1)) < 1 :=
    lt_of_lt_of_le hlt_ratio hle_ratio
  rw [div_lt_one hdenom_pos] at hratio_lt_one
  nlinarith [hratio_lt_one, hkey]


/-- Wallis bounds: `2 · 16ⁿ < C(2n,n)² (2n + 1) π` and `C(2n,n)² (4n + 1) π < 4 · 16ⁿ`. -/
theorem two_mul_sixteen_pow_lt_centralBinom_sq_mul_pi_and_lt (n : ℕ) :
    (2 : ℝ) * (16 : ℝ) ^ n < (↑(Nat.centralBinom n) : ℝ) ^ 2 * (2 * (↑n : ℝ) + 1) * π ∧
    (↑(Nat.centralBinom n) : ℝ) ^ 2 * (4 * ↑n + 1) * π < 4 * (16 : ℝ) ^ n := by
  exact ⟨lower_bound n, upper_bound n⟩

end

end Nat
