/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Lower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exact exponent comparison for the affine sequence

A rational upper bound for the extremal number suffices; the comparison uses integer powers of
the number of matchings rather than rounded logarithms.
-/

public section

namespace MathlibExt.GraphTheory.HexagonFreeCount

open Finset SimpleGraph

private theorem match_power : 2 ^ 1049 ≤ (6199668952527617 : ℕ) ^ 20 := by decide +kernel

private theorem integer_gap {q e : ℕ} (hq : 16 ≤ q) (he : 2 * e ≤ 51 * q ^ 4) :
    2 ^ (102 * e) < (6199668952527617 ^ ((q^4-q^2)/2) : ℕ) ^ 100 := by
  let b := (q ^ 4 - q ^ 2) / 2
  have q2 : 256 ≤ q ^ 2 := (Nat.pow_le_pow_left hq 2 : 16 ^ 2 ≤ q ^ 2)
  have q4 : 256 * q ^ 2 ≤ q ^ 4 := by
    calc
      _ ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) q2
      _ = _ := by ring
  have hlt : 102 * e < 5245 * b := by dsimp [b]; omega
  calc
    _ < 2 ^ (5245 * b) := Nat.pow_lt_pow_right (by decide) hlt
    _ = (2 ^ 1049) ^ (5 * b) := by rw [← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left match_power (5 * b)
    _ = (6199668952527617 ^ b) ^ 100 := by simp only [← pow_mul]; congr 1; omega

private theorem real_gap {q e : ℕ} (hq : 16 ≤ q) (he : 2 * e ≤ 51 * q ^ 4) :
    (2 : ℝ) ^ ((1 + 1 / 50) * (e : ℝ)) < (6199668952527617 ^ ((q^4-q^2)/2) : ℕ) := by
  have h := integer_gap hq he
  have h' : (2 : ℝ) ^ (102 * e) < ((6199668952527617 ^ ((q^4-q^2)/2) : ℕ) : ℝ) ^ 100 := by
    exact_mod_cast h
  by_contra! hle
  have hpow := pow_le_pow_left₀ (by positivity) hle 100
  have heq : ((2 : ℝ) ^ ((1 + 1 / 50) * (e : ℝ))) ^ (100 : ℕ) = (2 : ℝ) ^ (102 * e) := by
    rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast _ (102 * e)]
    congr 1
    push_cast
    ring
  rw [heq] at hpow
  exact (not_lt_of_ge hpow) h'

open Classical in
/-- **Exponent gap at an affine size.** For $q=2^{2m+1}\ge16$, if twice the extremal number of
the hexagon on $16q^3$ vertices is at most $51q^4$, then the number of labelled hexagon-free
graphs on those vertices exceeds $2^{(1+1/50)\operatorname{ex}(16q^3,C_6)}$. -/
theorem gap_of_extremal_le (m : ℕ) : let q := 2 ^ (2 * m + 1);
    16 ≤ q → 2 * extremalNumber (16 * q^3) (cycleGraph 6) ≤ 51 * q^4 →
      (2 : ℝ) ^ ((1 + 1 / 50 : ℝ) * (extremalNumber (16 * q^3) (cycleGraph 6) : ℝ)) <
        (univ.filter fun H : SimpleGraph (Fin (16*q^3)) => (cycleGraph 6).Free H).card := by
  intro q hq he
  apply (real_gap hq he).trans_le
  exact Nat.cast_le.mpr (BlockMatching.affine_lower m)

end MathlibExt.GraphTheory.HexagonFreeCount
