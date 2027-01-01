/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Analysis.UltraflatPolynomials.FlatPolynomial
import MathlibExt.Analysis.UltraflatPolynomials.Rounding

/-!
# Ultraflat unimodular polynomials exist

`unimodularUltraflat_holds`: for every `ε > 0` and every large `n`, some polynomial of degree `n`
with all coefficients of modulus `1` has modulus strictly between `(1 - ε) * √n` and
`(1 + ε) * √n` on the unit circle. The Lean proof is derived here, from `exists_flat_polynomial` in
`MathlibExt.Analysis.UltraflatPolynomials.FlatPolynomial` and `exists_unimodular_rounding` in
`MathlibExt.Analysis.UltraflatPolynomials.Rounding`.

## Attribution

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 4.31 (P. Erdős and D. Newman) (not read; unverified).
UnsolvedMath record UM-02304031 (`AMR-022-4031`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031Wanted

/-- The value at `z` of the polynomial `f(z) = ∑_{k=0}^{n} a_k z^k` with coefficients `a`. -/
noncomputable def polyEval {n : ℕ} (a : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k, a k * z ^ (k : ℕ)

/-- Erdős–Newman's question (D5): for every `ε > 0` and every `n > n₀(ε)` there is a polynomial
`f(z) = ∑_{k=0}^{n} a_k z^k` with `|a_k| = 1` and `(1 - ε) n^{1/2} < |f(z)| < (1 + ε) n^{1/2}` for
all `|z| = 1` (an ultraflat polynomial). -/
def unimodularUltraflat : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      (1 - ε) * Real.sqrt n < ‖polyEval a z‖ ∧ ‖polyEval a z‖ < (1 + ε) * Real.sqrt n

open MathlibExt.Analysis.UltraflatPolynomials Filter Topology

/-- The flat polynomial for a parameter near `log (n + 1) ^ 2`, rounded to unimodular
coefficients. -/
private theorem exists_unimodular_near {n : ℕ} {L : ℝ} (hL : L = Real.log ((n : ℝ) + 1))
    (hL1 : 1000 ≤ L) (hL2 : 17 * 2 ^ 24 * L ^ 48 ≤ Real.exp L) :
    ∃ a : Fin (n + 1) → ℂ, (∀ k, ‖a k‖ = 1) ∧ ∀ z : ℂ, ‖z‖ = 1 →
      |‖polyEval a z‖ - √((n : ℝ) + 1)| ≤ √((n : ℝ) + 1) * (214 / L + 80 / √L) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hL0 : 0 < L := by linarith
  set q : ℕ := ⌈L ^ 2⌉₊ with hq
  have hqL : L ^ 2 ≤ q := Nat.le_ceil _
  have hqL' : (q : ℝ) ≤ 2 * L ^ 2 := (Nat.ceil_lt_add_one (sq_nonneg L)).le.trans (by nlinarith)
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqL
  have hq1000 : 1000 ≤ q := by
    have : (1000 : ℝ) ≤ q := by nlinarith
    exact_mod_cast this
  have hq24 : 17 * q ^ 24 ≤ n + 1 := by
    have : 17 * (q : ℝ) ^ 24 ≤ (n : ℝ) + 1 := by
      calc 17 * (q : ℝ) ^ 24 ≤ 17 * (2 * L ^ 2) ^ 24 := by gcongr
        _ = 17 * 2 ^ 24 * L ^ 48 := by ring
        _ ≤ (n : ℝ) + 1 := by rwa [hL, Real.exp_log hN, ← hL] at hL2
    exact_mod_cast this
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_flat_polynomial hq1000 hq24
  obtain ⟨a, ha1, ha2⟩ := exists_unimodular_rounding c hc1 hc2
  refine ⟨a, ha1, fun z hz => ?_⟩
  -- the three parts of the error
  have h1 : 200 * √((n : ℝ) + 1) / q ≤ √((n : ℝ) + 1) * (200 / L) := by
    rw [mul_comm, mul_div_assoc]
    gcongr
    nlinarith
  have h2 : 2 * √(2 * Real.log (4 * ((n : ℝ) + 1) ^ 2)) * √(200 * ((n : ℝ) + 1) / q) ≤
      √((n : ℝ) + 1) * (80 / √L) := by
    have h3 : Real.log (4 * ((n : ℝ) + 1) ^ 2) ≤ 4 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, ← hL]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      push_cast
      linarith
    calc _ ≤ 2 * √(2 * (4 * L)) * √(200 * ((n : ℝ) + 1) / L ^ 2) := by gcongr
      _ = 2 * √(((n : ℝ) + 1) * (40 ^ 2 / L)) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          congr 2
          field_simp
          ring
      _ = √((n : ℝ) + 1) * (80 / √L) := by
          rw [Real.sqrt_mul hN.le, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
          ring
  have h4 : (7 : ℝ) ≤ √((n : ℝ) + 1) * (14 / L) := by
    have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN)
    rw [Real.log_sqrt hN.le, ← hL] at h5
    rw [mul_div_assoc', le_div_iff₀ hL0]
    linarith
  calc |‖polyEval a z‖ - √((n : ℝ) + 1)|
      ≤ |‖polyEval a z‖ - ‖∑ k, c k * z ^ (k : ℕ)‖| +
          |‖∑ k, c k * z ^ (k : ℕ)‖ - √((n : ℝ) + 1)| := abs_sub_le _ _ _
    _ ≤ √((n : ℝ) + 1) * (80 / √L) + √((n : ℝ) + 1) * (14 / L) +
          √((n : ℝ) + 1) * (200 / L) :=
        add_le_add ((abs_norm_sub_norm_le _ _).trans ((ha2 z hz).trans (add_le_add h2 h4)))
          ((hc3 z hz).trans h1)
    _ = _ := by ring

/--
Resolved true: Kahane's ultraflat polynomials satisfy `(1 - ε) n^{1/2} < |f(z)| < (1 + ε) n^{1/2}`
on `|z| = 1` for every `ε > 0` once `n` is large. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 4.31 (P.
Erdős and D. Newman); resolution: J.-P. Kahane, Sur les polynômes à coefficients unimodulaires,
Bull. London Math. Soc. 12 (1980), 321-342; as recorded on erdosproblems.com/230 (Problem 4.31 of
Hayman's list), erdosproblems.com/230 (the Erdős–Newman conjecture, 'Problem 4.31 in [Ha74]'):
'Kahane constructed ultraflat polynomials P(z) = ∑ a_k z^k with |a_k| = 1 such that P(z) = (1 +
o(1)) √n uniformly for all z with |z| = 1'; Bombieri and Bourgain (JEMS 2009) improve the error to
O(n^{7/18} (log n)^{O(1)}), https://www.erdosproblems.com/230.
-/
theorem unimodularUltraflat_holds : unimodularUltraflat := by
  intro ε hε
  set η := min (ε / 4) (1 / 2) with hηdef
  have hη : 0 < η := by positivity
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have h1 : ∀ᶠ x : ℝ in atTop, 214 / x + 80 / √x ≤ η := by
    have h2 : Tendsto (fun x : ℝ => 214 / x + 80 / √x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    exact (h2.eventually (gt_mem_nhds hη)).mono fun x hx => hx.le
  have h2 : ∀ᶠ x : ℝ in atTop, 17 * 2 ^ 24 * x ^ 48 ≤ Real.exp x := by
    filter_upwards [(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 48).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / (17 * 2 ^ 24)))] with x hx
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos x) (by norm_num)] at hx
    linarith
  have h3 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ η :=
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hη)).mono
      fun x hx => hx.le
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hlog.eventually (h1.and (h2.and (eventually_ge_atTop 1000)))).and h3)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨hE, hL2, hL1⟩, hnη⟩ := hn₀ n hn.le
  obtain ⟨a, ha1, ha2⟩ := exists_unimodular_near rfl hL1 hL2
  refine ⟨a, ha1, fun z hz => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le n₀).trans_lt hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hle : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hge : √((n : ℝ) + 1) ≤ √(n : ℝ) * (1 + η) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn0.le]
    rw [div_le_iff₀ hn0] at hnη
    nlinarith [mul_nonneg hn0.le (sq_nonneg η)]
  have h4 := abs_le.1 ((ha2 z hz).trans (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)))
  constructor
  · calc (1 - ε) * √(n : ℝ) < (1 - η) * √(n : ℝ) := mul_lt_mul_of_pos_right (by linarith) hs0
      _ ≤ (1 - η) * √((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ ≤ ‖polyEval a z‖ := by linarith [h4.1]
  · calc ‖polyEval a z‖ ≤ √((n : ℝ) + 1) * (1 + η) := by linarith [h4.2]
      _ ≤ √(n : ℝ) * (1 + η) * (1 + η) := mul_le_mul_of_nonneg_right hge (by linarith)
      _ < (1 + ε) * √(n : ℝ) := by nlinarith

end MathlibExt.Analysis.UltraflatUnimodularPolynomialsAMR22Problem4031Wanted
