/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational certificates for two real quadratic unit logarithms

The power series for the inverse hyperbolic tangent gives outward bounds for the logarithm of
an argument between one and two. Only the certificate is computed over the rationals.
-/

namespace MetaMathlibExt.StarkHeegner

private def partialLog (t : ℚ) : ℚ :=
  2 * ∑ i ∈ Finset.range 40, t ^ (2 * i + 1) / (2 * i + 1)

private theorem one_log_bound (u : ℚ) (hu : 1 ≤ u) :
    let t := (u - 1) / (u + 1)
    (partialLog t : ℝ) ≤ Real.log u ∧
      Real.log u ≤ ((partialLog t + 2 * t ^ 81 / (1 - t ^ 2) : ℚ) : ℝ) := by
  let t := (u - 1) / (u + 1)
  have hpos : (0 : ℚ) < u + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hpos.le
  have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith)
  have heq : ((1 + (t : ℝ)) / (1 - t)) = u := by
    apply (div_eq_iff (by exact_mod_cast sub_ne_zero.mpr ht1.ne' : (1 : ℝ) - t ≠ 0)).mpr
    have hmul : (t : ℝ) * ((u : ℝ) + 1) = (u : ℝ) - 1 := by
      exact_mod_cast (div_mul_cancel₀ (u - 1) hpos.ne' : t * (u + 1) = u - 1)
    linarith only [hmul]
  have hL := Real.sum_range_le_log_div (by exact_mod_cast ht0 : 0 ≤ (t : ℝ))
    (by exact_mod_cast ht1) 40
  have hU := Real.log_div_le_sum_range_add (by exact_mod_cast ht0 : 0 ≤ (t : ℝ))
    (by exact_mod_cast ht1) 40
  rw [heq] at hL hU
  change (partialLog t : ℝ) ≤ _ ∧ _ ≤ ((partialLog t + 2 * t ^ 81 / (1 - t ^ 2) : ℚ) : ℝ)
  unfold partialLog
  push_cast
  constructor
  · linarith only [hL]
  · rw [mul_div_assoc]
    linarith only [hU]

private theorem log_box (a b c : ℚ) (ha : 1 ≤ a) {x : ℝ} (hx : (a : ℝ) ≤ x)
    (hx' : x ≤ (b : ℝ))
    (hl : c ≤ partialLog ((a - 1) / (a + 1)))
    (hu : let t := (b - 1) / (b + 1)
      partialLog t + 2 * t ^ 81 / (1 - t ^ 2) ≤ c + 1 / 10 ^ 34) :
    (c : ℝ) ≤ Real.log x ∧ Real.log x ≤ (c : ℝ) + 1 / 10 ^ 34 := by
  have hab : a ≤ b := by exact_mod_cast hx.trans hx'
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (by linarith : 0 < a)
  have hL := (one_log_bound a ha).1
  have hU := (one_log_bound b (ha.trans hab)).2
  refine ⟨(by exact_mod_cast hl : (c : ℝ) ≤ _).trans (hL.trans (Real.log_le_log ha' hx)), ?_⟩
  calc
    Real.log x ≤ Real.log (b : ℝ) := Real.log_le_log (ha'.trans_le hx) hx'
    _ ≤ _ := hU
    _ ≤ ((c + 1 / 10 ^ 34 : ℚ) : ℝ) := Rat.cast_le.mpr hu
    _ = _ := by push_cast; rfl

private theorem sqrt_box (n a : ℕ) (hl : (a : ℝ) ^ 2 ≤ n * (10 ^ 37 : ℝ) ^ 2)
    (hu : (n : ℝ) * (10 ^ 37 : ℝ) ^ 2 ≤ (a + 1) ^ 2) :
    (a : ℝ) / 10 ^ 37 ≤ Real.sqrt n ∧ Real.sqrt n ≤ (a + 1) / 10 ^ 37 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hl
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hu

/-- **Rational approximation for two quadratic unit logarithms.** Set
$E=\log((5+\sqrt{21})/2)$ and $H=\log(23+4\sqrt{33})$. Then $E>1$ and
$|853205181503120H-2084640519559937E|<2\cdot10^{-15}$.

Source: [OpenMaths, *Class numbers II: class number one (and two)* (§4,
(18.14)–(18.16))][openmaths2026classnumbersii]. -/
public theorem unit_log_certificate :
    let E := Real.log ((5 + Real.sqrt 21) / 2)
    let H := Real.log (23 + 4 * Real.sqrt 33)
    1 < E ∧ |853205181503120 * H - 2084640519559937 * E| < 2 / 10 ^ 15 := by
  have htwo := log_box 2 2 (6931471805599453094172321214581765 / 10 ^ 34)
    (by decide +kernel) (x := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h21 := sqrt_box 21 45825756949558400065880471937280084889 (by norm_num) (by norm_num)
  have h33 := sqrt_box 33 57445626465380286598506114682189293182 (by norm_num) (by norm_num)
  have hE := log_box (1197821961869480000823505899216001061 / 10 ^ 36)
    (1197821961869480000823505899216001062 / 10 ^ 36) (1805048758525204598295926196641303 / 10 ^ 34)
    (by decide +kernel) (x := (5 + Real.sqrt 21) / 8) (by push_cast; linarith only [h21.1])
    (by push_cast; linarith only [h21.2]) (by decide +kernel) (by decide +kernel)
  have hH := log_box (1436820330817253582481326433527366164 / 10 ^ 36)
    (1436820330817253582481326433527366165 / 10 ^ 36) (3624325685333744678772031514664306 / 10 ^ 34)
    (by decide +kernel) (x := (23 + 4 * Real.sqrt 33) / 32) (by push_cast; linarith only [h33.1])
    (by push_cast; linarith only [h33.2]) (by decide +kernel) (by decide +kernel)
  have he : Real.log ((5 + Real.sqrt 21) / 2) = Real.log ((5 + Real.sqrt 21) / 8) +
      2 * Real.log 2 := by
    have hpow := Real.log_pow (2 : ℝ) 2
    norm_num only [Nat.cast_ofNat] at hpow
    rw [← hpow, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hh : Real.log (23 + 4 * Real.sqrt 33) = Real.log ((23 + 4 * Real.sqrt 33) / 32) +
      5 * Real.log 2 := by
    have hpow := Real.log_pow (2 : ℝ) 5
    norm_num only [Nat.cast_ofNat] at hpow
    rw [← hpow, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  push_cast at htwo hE hH
  dsimp only
  rw [he, hh, abs_lt]
  constructor
  · linarith only [htwo.1, hE.1]
  · constructor <;> linarith only [htwo.1, htwo.2, hE.1, hE.2, hH.1, hH.2]

end MetaMathlibExt.StarkHeegner
