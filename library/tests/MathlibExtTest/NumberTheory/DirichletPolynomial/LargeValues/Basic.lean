/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.VanDerCorputDerivativeTests
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValueEstimates
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Weight
import Mathlib.Tactic.NormNum

/-!
# Tests for the large values estimate for Dirichlet polynomials

Small examples for the additive energy, separated sets, the smooth weight, the exponential sum
of a set, annuli of integers, the divisor bound, the second-derivative test and the large values
estimate of Guth and Maynard.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.DirichletPolynomial.LargeValues.Basic

open MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

-- The empty set has no quadruples.
example : energy ∅ = 0 := by
  simp [energy]

-- A singleton has exactly one quadruple, all four entries equal.
example (t : ℝ) : energy {t} = 1 := by
  simp [energy, Finset.filter_singleton]

-- A singleton is separated at every scale.
example (t δ : ℝ) : Separated {t} δ := by
  intro s hs u hu hsu
  rw [Finset.mem_singleton] at hs hu
  exact absurd (hs.trans hu.symm) hsu

-- Two points at distance one are $1$-separated.
example : Separated {0, 1} 1 := by
  intro s hs u hu hsu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hu
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hsu | norm_num

-- The smooth weight vanishes at the left end of $[1, 2]$.
example : weight 1 = 0 := by
  simp [weight]

-- The smooth weight equals one in the middle of $[1, 2]$.
example : weight (3 / 2) = 1 :=
  weight_eq_one ⟨by norm_num, by norm_num⟩

-- At $v = 1$ every term of the exponential sum is $1$.
example (W : Finset ℝ) : expSum W 1 = W.card := by
  simp [expSum]

-- The integers $3$ and $-3$ lie in the annulus $2 \le |m| \le 4$, and $1$ does not.
example : (3 : ℤ) ∈ intAnnulus 2 4 ∧ (-3 : ℤ) ∈ intAnnulus 2 4 ∧ (1 : ℤ) ∉ intAnnulus 2 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [intAnnulus]

-- The constant in the divisor bound is at least one, by evaluating at $n = 1$.
example : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 10 : ℝ) := by
  obtain ⟨C, hC⟩ :=
    MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow (η := 1 / 10) (by norm_num)
  refine ⟨C, ?_, hC⟩
  simpa using hC 1

-- The second-derivative test for the phase $x^2$ on $[0, 1]$, where $\varphi'' = 2$.
example : ‖∫ x in (0 : ℝ)..1, Complex.exp ((x ^ 2 : ℝ) * Complex.I)‖ ≤ 6 / Real.sqrt 2 :=
  MathlibExt.Analysis.VanDerCorputDerivativeTests.norm_integral_exp_le_of_second_deriv
    (φ := fun x => x ^ 2) (φ' := fun x => 2 * x) (φ'' := fun _ => 2) zero_le_one two_pos
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul 2)
    continuousOn_const (fun x _ => by norm_num)

open MathlibExt.NumberTheory.LargeValueEstimatesWanted.LargeValueEstimates in
-- The large values bound at $N = V = 1$ and $T = 2$.
example : bound 1 1 2 = 4 := by
  norm_num [bound]

-- The large values estimate for the constant coefficients $b_n = 1$, $N = 1$ and the single point
-- $t = 0$, at which the polynomial equals $2$.
example : ∃ o : ℝ → ℝ, o =o[Filter.atTop] (1 : ℝ → ℝ) ∧
    (1 : ℝ) ≤ 2 ^ (o 2) *
      MathlibExt.NumberTheory.LargeValueEstimatesWanted.LargeValueEstimates.bound 1 1 2 := by
  obtain ⟨o, ho, h⟩ :=
    MathlibExt.NumberTheory.LargeValueEstimatesWanted.LargeValueEstimates.theorem_1_1
  refine ⟨o, ho, ?_⟩
  have h1 := h (fun _ => 1) (fun _ => by simp) 1 1 2 1 (fun _ => 0) one_pos one_pos one_lt_two
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => ⟨le_rfl, zero_le_two⟩)
    (fun _ => by norm_num [Finset.sum_const])
  exact_mod_cast h1

end MathlibExtTest.NumberTheory.DirichletPolynomial.LargeValues.Basic
