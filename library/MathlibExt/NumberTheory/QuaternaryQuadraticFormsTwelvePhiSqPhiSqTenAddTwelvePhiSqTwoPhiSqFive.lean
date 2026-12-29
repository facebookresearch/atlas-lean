/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqPhiSqTenAddFivePhiSqTwoPhiSqFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# A theta identity for two quaternary forms

We prove `MetaMathlibExt.twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five`
by combining the two Eisenstein formulas with Jacobi's four-square formula.
-/

open scoped ArithmeticFunction.sigma BigOperators

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

section Helpers

private lemma phi_quartic_combination (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 4 + 4 * (φ (q ^ 2)) ^ 4 - (φ (-q)) ^ 4 =
      -(2 / 3) * (𝐏 q - 𝐏 (q ^ 2) + 2 * 𝐏 (q ^ 4) - 8 * 𝐏 (q ^ 8)) := by
  have he := ramanujanThetaRaw_self_pow_four_eq_eisenstein q hq
  have h₂ := ramanujanThetaRaw_self_pow_four_eq_eisenstein (q ^ 2)
    (f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero)
  have hn := ramanujanThetaRaw_self_pow_four_eq_eisenstein (-q) (by simpa using hq)
  have hneg := eisenstein_neg q hq
  simp only [(by decide : Even 4).neg_pow] at hn
  norm_num only [← pow_mul, Nat.reduceMul] at he h₂ hn hneg ⊢
  linear_combination he + 4 * h₂ - hn + hneg / 3

end Helpers

/-- **A theta identity for $12\varphi(q)^2\varphi(q^{10})^2 + 12\varphi(q^2)^2\varphi(q^5)^2$.**
Let $q$ be a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$
for Ramanujan's theta function and $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then
$$
12\varphi(q)^2\varphi(q^{10})^2 + 12\varphi(q^2)^2\varphi(q^5)^2 = \varphi(q)^4 + 5\varphi(q^5)^4 +
4\varphi(q^2)^4 + 20\varphi(q^{10})^4 - \varphi(-q)^4 - 5\varphi(-q^5)^4 +
32q f_2^2 f_{10}^2 + 64q^2 f_4^2 f_{20}^2.
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 3.2. -/
public theorem twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five
    (q : ℂ) (hq : ‖q‖ < 1) :
    12 * (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 + 12 * (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      (φ q) ^ 4 + 5 * (φ (q ^ 5)) ^ 4 + 4 * (φ (q ^ 2)) ^ 4 + 20 * (φ (q ^ 10)) ^ 4
        - (φ (-q)) ^ 4 - 5 * (φ (-q ^ 5)) ^ 4
        + 32 * q * (𝔣 (q ^ 2)) ^ 2 * (𝔣 (q ^ 10)) ^ 2
        + 64 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
    := by
  have hA := phi_sq_mul_phi_sq_ten_eisenstein q hq
  have hB := phi_sq_two_mul_phi_sq_five_eisenstein q hq
  have hC := phi_quartic_combination q hq
  have hq5 := f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide : 5 ≠ 0)
  have hD := phi_quartic_combination (q ^ 5) hq5
  norm_num only [← pow_mul, Nat.reduceMul] at hA hB hC hD ⊢
  linear_combination 12 * hA + 12 * hB - hC - 5 * hD

end

end MetaMathlibExt
