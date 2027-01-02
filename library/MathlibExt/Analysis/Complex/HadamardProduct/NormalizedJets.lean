/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Wiman
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor coefficients at zero

Use the iterated derivative divided by the factorial. For analytic germs at zero,
multiplication by the variable shifts the coefficients up. Removing the constant
term and dividing by the variable shifts them down.
-/

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "J" => Complex.wimanTaylorCoefficient

variable {f g : ℂ → ℂ}

/-- The constant Taylor coefficient of `f` at zero is `f 0`. -/
public lemma coeff_zero (f : ℂ → ℂ) : J f 0 = f 0 := by
  simp [Complex.wimanTaylorCoefficient]

/-- Functions equal near zero have equal Taylor coefficients there. -/
public lemma coeff_congr (h : Filter.EventuallyEq (nhds 0) f g) (k : ℕ) : J f k = J g k := by
  rw [Complex.wimanTaylorCoefficient, Complex.wimanTaylorCoefficient, h.iteratedDeriv_eq]

/-- The order `k` coefficient of the derivative at zero equals `k+1` times the order
`k+1` coefficient of the original complex function, with Lean's total derivatives. -/
public lemma coeff_deriv (f : ℂ → ℂ) (k : ℕ) :
    J (deriv f) k = (k + 1 : ℂ) * J f (k + 1) := by
  rw [Complex.wimanTaylorCoefficient, Complex.wimanTaylorCoefficient, iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  have h : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

/-- For two functions analytic at zero, the order `k` Taylor coefficient of their
product is the convolution of their coefficients through order `k`. This is the
factorial normalization of `iteratedDeriv_fun_mul`. -/
public lemma coeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    J (fun z => f z * g z) k =
      ∑ i ∈ Finset.range (k + 1), J f i * J g (k - i) := by
  unfold Complex.wimanTaylorCoefficient
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : (k.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  field_simp

/-- Subtraction of functions analytic at zero subtracts their Taylor coefficients. -/
public lemma coeff_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    J (fun z => f z - g z) k = J f k - J g k := by
  simp only [Complex.wimanTaylorCoefficient, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,
    sub_div]

/-- Multiplication by the coordinate shifts the Taylor coefficients of a function
analytic at zero up by one place. -/
public lemma coeff_shift (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    J (fun z => z * f z) (k + 1) = J f k := by
  rw [coeff_mul (f := fun z => z) analyticAt_id hf, Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [Complex.wimanTaylorCoefficient]
  · intro i _ hi
    simp [Complex.wimanTaylorCoefficient, iteratedDeriv_fun_id_zero, hi]

/-- For `f` analytic at zero, the order `k` coefficient of its divided difference
at zero is the order `k+1` coefficient of `f`. -/
public lemma coeff_dslope (hf : AnalyticAt ℂ f 0) (k : ℕ) : J (dslope f 0) k = J f (k + 1) := by
  have h : (fun z => z * dslope f 0 z) = (fun z => f z - f 0) := by
    funext z
    simpa using sub_smul_dslope f 0 z
  rw [← coeff_shift (hf.dslope 0), h, coeff_sub hf analyticAt_const]
  simp [Complex.wimanTaylorCoefficient, iteratedDeriv_const]

end MathlibExt.Analysis.Complex.HadamardProduct
