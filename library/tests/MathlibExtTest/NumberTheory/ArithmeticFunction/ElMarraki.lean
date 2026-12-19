/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Identities
import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Props
import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.ExplicitBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for `ElMarraki` explicit Mertens convolution transfer
-/

open MetaMathlibExt.ElMarraki
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open MetaMathlibExt.BalazardBordelles (mertensSum)

example :
    ∑ n ∈ Finset.Icc 1 ⌊(1600 : ℝ)⌋₊, |(μ n : ℝ)| / n <
      (6 / Real.pi ^ 2) * Real.log 1600 + 1.166 :=
  sum_abs_moebius_div_lt le_rfl

example :
    ∑ k ∈ Finset.Icc 1 ⌊Real.exp 20⌋₊, |Λ k - 1| / (k : ℝ) <
      2 * Real.log (Real.exp 20) - 2 * Real.log (Real.log (Real.exp 20)) :=
  sum_abs_vonMangoldt_sub_one_div_lt le_rfl

example :
    mertensSum 10 = mertensSum 2 - N 2 / Real.log 2 + N 10 / Real.log 10 +
      ∫ u in Set.Ioc (2 : ℝ) 10, N u / (u * (Real.log u) ^ 2) :=
  el_marraki_eq35 (C := 2) (x := 10) (by norm_num) (by norm_num)

example
    (hM0 : ∀ u, 2160535 ≤ u → |mertensSum u| ≤ u / 4345)
    (hM_mid : ∀ u, 685 ≤ u → u < 2160535 → |mertensSum u| ≤ 0.10917 * u / Real.log u)
    (hρ1 : ∀ v, Real.exp 22 < v → |rho v| ≤ 0.00776291 * v / Real.log v)
    (hρ2 : ∀ v, 1 < v → |rho v| ≤ 8.072 * v / (Real.log v) ^ 2)
    (hρ3 : ∀ v, 1 < v → |rho v| ≤ 10644 * v / (Real.log v) ^ 3) :
    (∀ x, 685 ≤ x → |mertensSum x| ≤ 0.10917 * x / Real.log x) ∧
    (∀ x, 1 < x → |mertensSum x| ≤ 362.7 * x / (Real.log x) ^ 2) :=
  ⟨el_marraki_thm2 hM0 hM_mid hρ1 hρ2,
   el_marraki_thm3_cor hM0 hM_mid hρ1 hρ2 hρ3⟩

example {B R v0 : ℝ} (hB : 0 < B) (hR : 1 < R)
    (hrho : ∀ v, v0 ≤ v →
      |rho v| ≤ B * v * (Real.log v / R) ^ (1 / 4 : ℝ) / Real.exp (Real.sqrt (Real.log v / R))) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → |mertensSum x| ≤ C * x / (Real.log x) ^ 3 :=
  mertens_all_powers_of_el_marraki_pnt hB hR hrho 3

-- Convention-sensitive regression: `rho (-1) = 0` (natural-number floor vanishes on negatives).
example : rho (-1) = 0 := by
  unfold rho Chebyshev.psi
  have hfl : ⌊(-1 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  simp [hfl]

-- Boundary check of the 3-term hyperbola identity at `x = y = 1` (`N 1 = 0, M 1 = 1, rho 1 = -1`).
example :
    -N 1 - 1 =
      (∑ k ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, (Λ k - 1) * mertensSum (1 / k)) +
      (∑ j ∈ Finset.Icc 1 ⌊(1 : ℝ) / 1⌋₊, (μ j : ℝ) * rho (1 / j)) -
      rho 1 * mertensSum (1 / 1) ∧
    N 1 = 0 ∧ mertensSum 1 = 1 ∧ rho 1 = -1 := by
  refine ⟨el_marraki_lemma3 le_rfl one_pos, ?_, ?_, ?_⟩
  · unfold N; simp
  · unfold mertensSum; simp
  · unfold rho Chebyshev.psi
    rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num]
    simp
