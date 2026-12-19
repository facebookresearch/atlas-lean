/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Log.PazukiLogarithmicError

/-!
# Pazuki's Corollary 1.3 (2) from Corollary 1.3 (1) and Lemma 5.7

Let `g ≥ 1` and `r ≥ 2`, and let `H_Θ, H_F ≥ 1` be real numbers with
`|H_Θ - H_F / 2| ≤ C₁(g, r) log(H_Θ + 2)`; in Pazuki's comparison `H_Θ = max(h_Θ(A, L), 1)` and
`H_F = max(h_F^Del(A), 1)`, and this hypothesis is his Corollary 1.3 (1) in the form of Remark 1.5.
Then `|H_Θ - H_F / 2| ≤ C₂(g, r) log(min(H_Θ, H_F) + 2)`, his Corollary 1.3 (2)
(`Pazuki.abs_sub_le_C₂_mul_log_min`). The statement is about real numbers.

## Proof

Pazuki deduces (2) from (1) with his Lemma 5.7 (`Pazuki.abs_sub_le_mul_log_two_add_min`), leaving
the choice of its arguments implicit. Take `a = 2 H_Θ`, `b = H_F ≥ 1` and `c = 2 C₁(g, r) ≥ 2`
(as `C₁(g, r) = 6 r^{2g} log(r^{2g}) ≥ 24 log 4`): then
`|a - b| = 2 |H_Θ - H_F / 2| ≤ c log(H_Θ + 2) ≤ c log(2 + a)`, so the lemma gives
`|a - b| ≤ c̃ log(2 + min(a, b))` with `c̃ = Pazuki.lemma57Constant c`. With `μ = min(H_Θ, H_F)`,
`min(a, b) ≤ 2μ`, and `log(2 + 2μ) ≤ (1 + log 2 / log 3) log(μ + 2)` as `μ + 2 ≥ 3`. So
`|H_Θ - H_F / 2| ≤ (c̃ / 2)(1 + log 2 / log 3) log(μ + 2)`, and
`(c̃ / 2)(1 + log 2 / log 3) ≤ C₂(g, r)` is `Pazuki.secondComparison_constant_le`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
read in arXiv:0907.1458v2: Corollary 1.3 (2), with `C₂(g, r)`, p. 22, and its proof from (1) and
Lemma 5.7 in §5.2.1, pp. 42–43.
-/

set_option autoImplicit false

open Real

namespace Pazuki

/-- **Pazuki's Corollary 1.3 (2), as an inequality of real numbers.** Let `g ≥ 1`, `r ≥ 2`, and
let `H_Θ, H_F ≥ 1` be real numbers with `|H_Θ - H_F / 2| ≤ C₁(g, r) log(H_Θ + 2)` (Corollary 1.3 (1)
in the form of Remark 1.5). Then `|H_Θ - H_F / 2| ≤ C₂(g, r) log(min(H_Θ, H_F) + 2)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
read in arXiv:0907.1458v2: Corollary 1.3 (2), p. 22, and §5.2.1, pp. 42–43. -/
public theorem abs_sub_le_C₂_mul_log_min (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (HΘ HF : ℝ)
    (hHΘ : 1 ≤ HΘ) (hHF : 1 ≤ HF) (h1 : |HΘ - HF / 2| ≤ C₁ g r * log (HΘ + 2)) :
    |HΘ - HF / 2| ≤ C₂ g r * log (min HΘ HF + 2) := by
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  -- `C₁(g, r) ≥ 1`, as `r^{2g} ≥ 4` and `log 4 ≥ 1`
  have hC₁ : 1 ≤ C₁ g r := by
    have hR : (4 : ℝ) ≤ (r : ℝ) ^ (2 * g) := by
      have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (r : ℝ) ^ 2 := by gcongr
        _ ≤ (r : ℝ) ^ (2 * g) := pow_le_pow_right₀ (by linarith) (by omega)
    have hl : 1 / 2 ≤ log ((r : ℝ) ^ (2 * g)) := by
      have := one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < (r : ℝ) ^ (2 * g))
      have hinv : ((r : ℝ) ^ (2 * g))⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hR
      linarith
    unfold C₁
    nlinarith
  -- Lemma 5.7 with `a = 2 H_Θ`, `b = H_F`, `c = 2 C₁`
  have hab : |2 * HΘ - HF| ≤ 2 * C₁ g r * log (2 + 2 * HΘ) := by
    have e : |2 * HΘ - HF| = 2 * |HΘ - HF / 2| := by
      rw [← abs_two, ← abs_mul, abs_two]
      ring_nf
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) (by linarith)
  have h57 := abs_sub_le_mul_log_two_add_min hHF (by linarith) hab
  set μ := min HΘ HF with hμ
  have hμ1 : 1 ≤ μ := le_min hHΘ hHF
  have hmin : min (2 * HΘ) HF ≤ 2 * μ := by
    rw [hμ, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min le_rfl (by linarith)
  have hpos : 0 < log (2 + min (2 * HΘ) HF) :=
    log_pos (by linarith [le_min (by linarith : (1 : ℝ) ≤ 2 * HΘ) hHF])
  have hct : 0 ≤ lemma57Constant (2 * C₁ g r) :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h57) hpos
  -- `log(2 + 2μ) ≤ (1 + log 2 / log 3) log(μ + 2)`
  have hL3 : log 3 ≤ log (μ + 2) := log_le_log (by norm_num) (by linarith)
  have hLμ : 0 < log (μ + 2) := hlog3.trans_le hL3
  have hlog : log (2 + min (2 * HΘ) HF) ≤ (1 + log 2 / log 3) * log (μ + 2) := by
    have h1' : log (2 + min (2 * HΘ) HF) ≤ log 2 + log (μ + 2) := by
      rw [← log_mul (by norm_num) (by linarith)]
      exact log_le_log (by linarith [le_min (by linarith : (1 : ℝ) ≤ 2 * HΘ) hHF])
        (by linarith)
    have h2' : log 2 ≤ log 2 / log 3 * log (μ + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
      exact mul_le_mul_of_nonneg_left hL3 (log_nonneg (by norm_num))
    linarith
  have hfin : |2 * HΘ - HF| ≤
      lemma57Constant (2 * C₁ g r) * ((1 + log 2 / log 3) * log (μ + 2)) :=
    h57.trans (mul_le_mul_of_nonneg_left hlog hct)
  have hC₂ := mul_le_mul_of_nonneg_right (secondComparison_constant_le g r hg hr) hLμ.le
  have e : |HΘ - HF / 2| = |2 * HΘ - HF| / 2 := by
    rw [show 2 * HΘ - HF = 2 * (HΘ - HF / 2) by ring, abs_mul, abs_two]
    ring
  rw [e]
  calc |2 * HΘ - HF| / 2
      ≤ lemma57Constant (2 * C₁ g r) * ((1 + log 2 / log 3) * log (μ + 2)) / 2 := by
        linarith
    _ = lemma57Constant (2 * C₁ g r) / 2 * (1 + log 2 / log 3) * log (μ + 2) := by ring
    _ ≤ C₂ g r * log (μ + 2) := hC₂

end Pazuki
