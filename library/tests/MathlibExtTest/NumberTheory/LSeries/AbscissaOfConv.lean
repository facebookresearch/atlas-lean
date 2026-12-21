/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.AbscissaOfConv

@[expose] public section

/-!
# Tests for the abscissa of convergence

The zero sequence converges everywhere, so its abscissa of convergence is `⊥`. For the constant
sequence `1` (the coefficients of the Riemann zeta function), the coefficients are nonnegative,
so the two abscissae agree.
-/

namespace AbscissaOfConvTest

open LSeries SummationFilter
open scoped ComplexOrder

/-- The Dirichlet series of the zero sequence converges at every point. -/
theorem summable_conditional_zero (s : ℂ) : Summable (term (0 : ℕ → ℂ) s) (conditional ℕ) :=
  summable_conditional_iff_exists_tendsto.mpr ⟨0, by simp [term]⟩

/-- The abscissa of convergence of the zero sequence is `⊥`. -/
theorem abscissaOfConv_zero : abscissaOfConv (0 : ℕ → ℂ) = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦ ?_
  refine (abscissaOfConv_le_of_summable_conditional
    (summable_conditional_zero ((y - 1 : ℝ) : ℂ))).trans_lt ?_
  simp only [Complex.ofReal_re]
  exact_mod_cast (by linarith : y - 1 < y)

-- For nonnegative coefficients the two abscissae coincide.
example : abscissaOfConv (fun _ ↦ (1 : ℂ)) = abscissaOfAbsConv (fun _ ↦ (1 : ℂ)) :=
  abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg fun _ ↦ zero_le_one

-- The general inequalities between the two abscissae.
example (f : ℕ → ℂ) :
    abscissaOfConv f ≤ abscissaOfAbsConv f ∧ abscissaOfAbsConv f ≤ abscissaOfConv f + 1 :=
  ⟨abscissaOfConv_le_abscissaOfAbsConv f, abscissaOfAbsConv_le_abscissaOfConv_add_one f⟩

end AbscissaOfConvTest
