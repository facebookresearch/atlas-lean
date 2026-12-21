/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountAsymptotic
import Mathlib.Tactic.NormNum.GCD

/-!
# Tests for the asymptotic formula for higher `a`-numbers

Concrete instances of `higherANumberLatticeCount_asymptotic` with the leading coefficient and the
period evaluated: `p = 5`, `d = 4`, `r = 1` (here `D_r = 1`, so the period is `2`), and `p = 7`,
`d = 6`, `r = 2` (here `D_r = 10` and `7` has order `4` modulo `10`, so the period is `4`).

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Theorem 2 (`integers-2026-A78-thm-2`).
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountAsymptotic

/-- For `p = 5`, `d = 4`, `r = 1` the leading coefficient is `2/15` and the period is `2`. -/
example : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℚ, ∃ ν : ℕ → ℚ, (∀ n ≥ N, ν (n + 2) = ν n) ∧
    ∀ n ≥ N, higherANumberLatticeCount 5 4 1 n = 2 / 15 * (5 : ℚ) ^ (2 * n) + lam * n + ν n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨N, hN, lam, ν, h1, h2⟩ :=
    higherANumberLatticeCount_asymptotic 5 4 (by norm_num) 1 one_pos
  have hval : padicValNat 5 5 = 1 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (by norm_num)
  obtain ⟨G, hG, h1⟩ : ∃ G : ℕ, G = 1 ∧
      ∀ n ≥ N, ν (n + Nat.lcm 2 (orderOf ((5 : ℕ) : ZMod G))) = ν n :=
    ⟨_, by norm_num [primeToPDen, hval], h1⟩
  subst hG
  rw [orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)] at h1
  norm_num at h1 h2
  exact ⟨N, hN, lam, ν, h1, h2⟩

/-- For `p = 7`, `d = 6`, `r = 2` the leading coefficient is `9/40` and the period is `4`. -/
example : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℚ, ∃ ν : ℕ → ℚ, (∀ n ≥ N, ν (n + 4) = ν n) ∧
    ∀ n ≥ N, higherANumberLatticeCount 7 6 2 n = 9 / 40 * (7 : ℚ) ^ (2 * n) + lam * n + ν n := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨N, hN, lam, ν, h1, h2⟩ :=
    higherANumberLatticeCount_asymptotic 7 6 (by norm_num) 2 two_pos
  have hval : padicValNat 7 10 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by norm_num)
  have hord : orderOf ((7 : ℕ) : ZMod 10) = 4 :=
    (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩
  obtain ⟨G, hG, h1⟩ : ∃ G : ℕ, G = 10 ∧
      ∀ n ≥ N, ν (n + Nat.lcm 2 (orderOf ((7 : ℕ) : ZMod G))) = ν n :=
    ⟨_, by norm_num [primeToPDen, hval], h1⟩
  subst hG
  rw [hord] at h1
  norm_num at h1 h2
  exact ⟨N, hN, lam, ν, h1, h2⟩

/-- The periodic part repeats along every multiple of the period. -/
example : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℚ, ∃ ν : ℕ → ℚ, (∀ n ≥ N, ∀ m, ν (n + 4 * m) = ν n) ∧
    ∀ n ≥ N, higherANumberLatticeCount 7 6 2 n = 9 / 40 * (7 : ℚ) ^ (2 * n) + lam * n + ν n := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨N, hN, lam, ν, h1, h2⟩ :=
    higherANumberLatticeCount_asymptotic 7 6 (by norm_num) 2 two_pos
  have hval : padicValNat 7 10 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by norm_num)
  have hord : orderOf ((7 : ℕ) : ZMod 10) = 4 :=
    (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩
  obtain ⟨G, hG, h1⟩ : ∃ G : ℕ, G = 10 ∧
      ∀ n ≥ N, ν (n + Nat.lcm 2 (orderOf ((7 : ℕ) : ZMod G))) = ν n :=
    ⟨_, by norm_num [primeToPDen, hval], h1⟩
  subst hG
  rw [hord] at h1
  norm_num at h1 h2
  refine ⟨N, hN, lam, ν, fun n hn m => ?_, h2⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n + 4 * (m + 1) = n + 4 * m + 4 by ring, h1 _ (by omega), ih]

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountAsymptotic
