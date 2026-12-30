/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientSigmaDistribution
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for the totient of the divisor sum
-/

namespace MathlibExtTest.NumberTheory.TotientSigmaDistribution

open Asymptotics Filter

/-- The constant threshold `f = 1` yields a set of asymptotic density zero. -/
example : (fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
    (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℝ)) =o[atTop]
    (fun x => x) := by
  have hlog₁ := Real.tendsto_log_atTop
  have hlog₄ : Tendsto (fun x => Real.log (Real.log (Real.log (Real.log x)))) atTop atTop :=
    hlog₁.comp (hlog₁.comp (hlog₁.comp hlog₁))
  have hf : (fun _ : ℝ => (1 : ℝ)) =o[atTop]
      (fun x => Real.log (Real.log (Real.log (Real.log x)))) :=
    (isLittleO_const_left_of_ne one_ne_zero).mpr (tendsto_norm_atTop_atTop.comp hlog₄)
  simpa only [div_one] using
    (MetaMathlibExt.card_totient_sigma_ge_div_isBigO (f := fun _ => 1)
      (hpos := fun _ _ => zero_lt_one) (hmono := monotoneOn_const) (hf := hf)).2

/-- At a nonintegral cutoff, the integer `1` is counted when the threshold is attained exactly. -/
example : ((Finset.Icc 1 ⌊(3 / 2 : ℝ)⌋₊).filter fun n : ℕ =>
    (n : ℝ) ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card = 1 := by
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  rw [hfloor, Finset.Icc_self, Finset.filter_eq_self.mpr]
  · exact Finset.card_singleton _
  · intro n hn
    rw [Finset.mem_singleton.mp hn, ArithmeticFunction.sigma_one, Nat.totient_one]

/-- The fixed-threshold estimate specializes to `c = 3/2` with coefficient `π²/9`. -/
example : ∃ C : ℝ, ∀ᶠ x in atTop,
    (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => (3 / 2 : ℝ) * n ≤
      (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℝ) ≤
      Real.pi ^ 2 * x / (9 * Real.log (Real.log (Real.log (Real.log x)))) +
        C * (x * Real.log (Real.log (Real.log x)) /
          (Real.log x ^ (1 / Real.log (Real.log (Real.log x))) *
            Real.log (Real.log (Real.log (Real.log x))))) := by
  convert MetaMathlibExt.card_totient_sigma_ge_mul_le (3 / 2) (by norm_num) using 1
  norm_num

/-- Below `9/2`, only `n = 4` attains the threshold `3n/2`; equality must count. -/
example : ((Finset.Icc 1 ⌊(9 / 2 : ℝ)⌋₊).filter fun n : ℕ => (3 / 2 : ℝ) * n ≤
    (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)) = {4} := by
  have hf : ⌊(9 / 2 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  rw [hf]
  have hh (n : ℕ) : (3 / 2 : ℝ) * n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ) ↔
      3 * n ≤ 2 * Nat.totient (ArithmeticFunction.sigma 1 n) := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp_rw [hh]
  decide +kernel

-- The totalized logarithms at n = 1 give a zero threshold, so this small integer really is
-- counted. It cannot be silently discarded when extending the cutoff to a positive function.
example : ((Finset.Icc 1 1).filter fun n : ℕ =>
    (n : ℝ) / Real.log (Real.log (Real.log (Real.log (Real.log n)))) <
      (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card = 1 := by
  rw [Finset.Icc_self, Finset.filter_eq_self.mpr]
  · exact Finset.card_singleton _
  · intro n hn
    rw [Finset.mem_singleton.mp hn]
    norm_num [ArithmeticFunction.sigma_one]

-- A client can put a non-strict cutoff on the size of each strict-exception set.
example : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ‖(((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
      (n : ℝ) / Real.log (Real.log (Real.log (Real.log (Real.log n)))) <
        (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℝ)‖ ≤
      C * ‖x * Real.log (Real.log (Real.log (Real.log (Real.log x)))) /
        Real.log (Real.log (Real.log (Real.log x)))‖ :=
  MetaMathlibExt.card_totient_sigma_gt_div_log_five_isBigO.bound

-- The same constant works at the inclusive cutoff for 2 and throughout the range for 5.
example : ∃ C : ℝ, 0 < C ∧
    (((Finset.Icc 1 ⌊Real.exp 2⌋₊).filter fun n => ¬ 2 ∣ ArithmeticFunction.sigma 1 n).card : ℝ) ≤
      C * Real.exp 2 * (Real.log 2 / 2) ∧
    ∀ x : ℝ, Real.exp 5 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n => ¬ 5 ∣ ArithmeticFunction.sigma 1 n).card : ℝ) ≤
        C * x * (Real.log (Real.log x) / Real.log x) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := MetaMathlibExt.card_not_dvd_sigma_le
  refine ⟨C, hC, ?_, fun x hx => ?_⟩
  · simpa only [Nat.cast_ofNat, Real.log_exp, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      Real.rpow_one] using h 2 Nat.prime_two (Real.exp 2) (by norm_num)
  · convert h 5 (by decide) x (by simpa using hx) using 1
    norm_num

-- A prime in the residue class dividing n exactly once suffices: 3 divides σ(2), but not σ(4).
example : ((Finset.Icc 1 4).filter fun n : ℕ => ¬ 3 ∣ ArithmeticFunction.sigma 1 n) =
    {1, 3, 4} := by decide +kernel

end MathlibExtTest.NumberTheory.TotientSigmaDistribution
