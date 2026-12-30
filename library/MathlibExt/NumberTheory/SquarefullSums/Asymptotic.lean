/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Counting sums of two squarefull numbers (Erdős Problem 1081)

Erdős Problem 1081: let `A(x)` count the `n ≤ x` which are the sum of two squarefull numbers. Is it
true that `A(x) ∼ c x / (log x)^{1/2}` for some `c > 0`?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.KFull
import MathlibExt.NumberTheory.SquarefullSums.DisjointContributions
import MathlibExt.NumberTheory.SquarefullSums.DyadicUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.NumberTheory.SumsOfTwoSquarefullErdosProblem1081Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1081, https://www.erdosproblems.com/1081 (status
DISPROVED). UnsolvedMath record UM-30007158 (`EP-1081`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Squarefull is `MathlibExt`'s `Nat.IsKFull 2` (`m ≠ 0` and `p ∣ m → p² ∣ m` for every prime `p`;
`1` is squarefull); allowing `0` would add only the squarefull numbers themselves, `O(x^{1/2})` of
them. `x` runs through the natural numbers.

The proof compares reciprocal sums at dyadic heights. The proposed
asymptotic gives an upper bound proportional to the square root of
the exponent. Disjoint families from quadratic fields exceed every
such bound.
-/

/-- `A(x)`: the number of `n ≤ x` that are the sum of two squarefull numbers. -/
noncomputable def sumTwoSquarefullCount (x : ℕ) : ℕ :=
  {n : ℕ | n ≤ x ∧ ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b}.ncard

/-- Erdős Problem 1081: `A(x) ∼ c x / (log x)^{1/2}` for some `c > 0`. -/
def sumTwoSquarefullAsymptotic : Prop :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
    (fun x : ℕ => (sumTwoSquarefullCount x : ℝ) / (c * x / Real.sqrt (Real.log x)))
    Filter.atTop (nhds 1)

/--
Resolved false: Odoni disproved it, and Blomer and Granville proved `A(x) = (log log x)^{O(1)} x /
(log x)^α` with `α = 1 - 2^{-1/3} < 1/2`, so `A(x) / (x / (log x)^{1/2}) → ∞`;
erdosproblems.com/1081 lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem
#1081, https://www.erdosproblems.com/1081 (status DISPROVED); resolution: R. W. K. Odoni, A problem
of Erdős on sums of two squarefull numbers, Acta Arith. (1981), 145-162; V. Blomer and A. Granville,
Estimates for representation numbers of quadratic forms, Duke Math. J. (2006), 261-302, Odoni
disproved it; Blomer-Granville: A(x) = (log log x)^{O(1)} x / (log x)^α with α = 1 - 2^{-1/3} ≈
0.2063 (erdosproblems.com/1081), https://www.erdosproblems.com/1081.
-/
public theorem sumTwoSquarefullAsymptotic_refuted : ¬ sumTwoSquarefullAsymptotic := by
  rintro ⟨c, hc, hlim⟩
  let A := {n : ℕ | ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b}
  have hcount : ∀ᶠ x : ℕ in Filter.atTop,
      (sumTwoSquarefullCount x : ℝ) ≤ 2 * c * x / Real.sqrt (Real.log x) := by
    filter_upwards [Filter.eventually_gt_atTop 1, hlim.eventually (gt_mem_nhds one_lt_two)]
      with x hx h
    have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
    have hd : 0 < c * x / Real.sqrt (Real.log x) := by positivity
    rw [mul_assoc, mul_div_assoc]
    exact ((div_lt_iff₀ hd).mp h).le
  obtain ⟨C, hu⟩ := SquarefullSums.dyadic_upper A (mul_pos two_pos hc) hcount
  have ht : Filter.Tendsto (fun J : ℕ => 192 * J) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J (by decide : 0 < 192))
      Filter.tendsto_id
  obtain ⟨J, hJ, s, hs, h⟩ := ((ht.eventually hu).and
    (SquarefullSums.many_sums (C * Real.sqrt 192))).exists
  have hub := hJ s hs
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), ← mul_assoc] at hub
  exact h.not_ge hub

end MathlibExt.NumberTheory.SumsOfTwoSquarefullErdosProblem1081Wanted
