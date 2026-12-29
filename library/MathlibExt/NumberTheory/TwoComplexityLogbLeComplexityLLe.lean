/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.TwoComplexityLowerBound
public import MathlibExt.NumberTheory.TwoComplexitySum
public import MathlibExt.NumberTheory.TwoComplexityComplexityLDecomp
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddOneIff
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
public import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
public import MathlibExt.NumberTheory.TwoComplexityLogbTwoBounds
public import MathlibExt.NumberTheory.TwoComplexityTenPowFive
public import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions

/-!
# Logarithmic bounds for the $l$-complexity

The theorem `logb_le_complexityL_le` bounds the complexity of a positive multiple of the base
above and below in terms of its logarithm.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

section Helpers

private theorem build_add_copies {l k n : ℕ} (h : CanBuild l k n) (r : ℕ) :
    CanBuild l (k + r) (n + r * l) := by
  induction r with
  | zero => simpa only [add_zero, zero_mul] using h
  | succ r ih =>
    simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using ih.add CanBuild.base

private theorem exists_build_le_logb (l : ℕ) (hl : 1 < l) (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, CanBuild l k (m * l) ∧ (k : ℝ) ≤ l * Real.logb l ((m * l : ℕ) : ℝ) - 1 := by
  have hl' : (1 : ℝ) < l := by exact_mod_cast hl
  have hl₀ : (0 : ℝ) < l := zero_lt_one.trans hl'
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hml : m < l
    · have hb : CanBuild l m (m * l) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        simpa only [Nat.add_mul, one_mul] using build_add_copies (CanBuild.base (l := l)) r
      have hle : l ≤ m * l := by simpa only [one_mul] using Nat.mul_le_mul_right l hm
      have hlog : 1 ≤ Real.logb l ((m * l : ℕ) : ℝ) := by
        rw [← Real.logb_self_eq_one hl']
        exact Real.logb_le_logb_of_le hl' hl₀ (by exact_mod_cast hle)
      have hcost : (m : ℝ) + 1 ≤ l := by exact_mod_cast (show m + 1 ≤ l from hml)
      exact ⟨m, hb, by linarith only [hcost, mul_le_mul_of_nonneg_left hlog hl₀.le]⟩
    · -- A base-l digit costs one multiplication and at most l - 1 extra copies.
      let q := m / l
      let r := m % l
      have hq : 1 ≤ q := Nat.div_pos (le_of_not_gt hml) (by omega)
      have hqm : q < m := Nat.div_lt_self (by omega) hl
      have hr : r < l := Nat.mod_lt m (by omega)
      have hqr : q * l + r = m := by
        simpa only [mul_comm, add_comm] using Nat.mod_add_div m l
      have hle : q * l * l ≤ m * l :=
        Nat.mul_le_mul_right l (hqr ▸ Nat.le_add_right (q * l) r)
      obtain ⟨k, hk, hbound⟩ := ih q hqm hq
      refine ⟨k + 1 + r, ?_, ?_⟩
      · simpa only [← Nat.add_mul, hqr] using build_add_copies (hk.mul CanBuild.base) r
      · have hq₀ : (0 : ℝ) < ((q * l : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < q) (by omega : 0 < l)
        have hlog : Real.logb l ((q * l : ℕ) : ℝ) + 1 ≤ Real.logb l ((m * l : ℕ) : ℝ) := by
          calc
            _ = Real.logb l (((q * l : ℕ) : ℝ) * l) := by
              rw [Real.logb_mul hq₀.ne' hl₀.ne', Real.logb_self_eq_one hl']
            _ ≤ Real.logb l ((m * l : ℕ) : ℝ) :=
              Real.logb_le_logb_of_le hl' (mul_pos hq₀ hl₀) (by exact_mod_cast hle)
        have hcost : (r : ℝ) + 1 ≤ l := by exact_mod_cast (show r + 1 ≤ l from hr)
        push_cast only [Nat.cast_add, Nat.cast_one]
        linarith only [hbound, hcost, mul_le_mul_of_nonneg_left hlog hl₀.le]

end Helpers

/-- **Logarithmic bounds for the $l$-complexity.** Write $\|n\|_l$ for the $l$-complexity of
$n$. Let $l > 1$ be a natural number and let $n$ be a positive multiple of $l$. Then
$\log_l n \le \|n\|_l \le l \log_l n - 1$, where $\log_l$ is the real logarithm to base $l$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 1. -/
public theorem logb_le_complexityL_le (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    Real.logb l n ≤ (complexityL l n : ℝ) ∧
      (complexityL l n : ℝ) ≤ l * Real.logb l n - 1
    := by
  obtain ⟨m, rfl⟩ := hln
  have hm : 1 ≤ m := by
    by_contra! hm
    have : m = 0 := by omega
    simp [this] at hn
  have hl' : (1 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨k, hk, hbound⟩ := exists_build_le_logb l hl m hm
  have hbuild : CanBuild l k (l * m) := by simpa only [mul_comm] using hk
  have hmin := complexityL_spec ⟨k, hbuild⟩
  have hmax := (canBuild_max l _ hl hmin.one_le).2 _ hmin
  constructor
  · calc
      Real.logb l ((l * m : ℕ) : ℝ) ≤ Real.logb l ((l : ℝ) ^ complexityL l (l * m)) :=
        Real.logb_le_logb_of_le hl' (by exact_mod_cast hn) (by exact_mod_cast hmax)
      _ = (complexityL l (l * m) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hl', mul_one]
  · rw [mul_comm l m]
    exact (by exact_mod_cast complexityL_min_le hk :
      (complexityL l (m * l) : ℝ) ≤ k).trans hbound

end MathlibExt.NumberTheory.TwoComplexityWanted
