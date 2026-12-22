/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.DFinite
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic

/-!
# Tests for D-finite power series

The exponential series `exp` over `ℚ` satisfies `exp' - exp = 0`, so it is D-finite of order at most
`1`, hence of order at most `3`, and the `ℚ(x)`-span of its derivatives in `ℚ((x))` is
finite-dimensional. It is not D-finite of order at most `0`, as it is nonzero, so that span has
dimension `1`. In the expression $0D^2+D-1$, the quadratic coefficient is zero. The operator $D-1$
has leading coefficient one and annihilates the exponential series. The zero series is D-finite of
order at most `0`, and over `ZMod 2` every power series is D-finite of order at most `2`.
-/

@[expose] public section

set_option autoImplicit false

open PowerSeries Polynomial LaurentSeries
open scoped RatFunc

namespace MathlibExtTest.RingTheory.PowerSeries.DFinite

theorem isDFiniteOfOrder_exp_one : IsDFiniteOfOrder (exp ℚ) 1 := by
  refine ⟨fun j => if j = 1 then 1 else -1, by simp, ?_⟩
  simp [Finset.sum_range_succ, derivative_exp]

theorem not_isDFiniteOfOrder_exp_zero : ¬IsDFiniteOfOrder (exp ℚ) 0 := by
  rintro ⟨p, hp, h⟩
  have h' : (p 0 : ℚ⟦X⟧) * exp ℚ = 0 := by simpa using h
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact hp (Polynomial.coe_eq_zero_iff.1 h0)
  · simpa using congrArg PowerSeries.constantCoeff h0

example : IsDFiniteOfOrder (exp ℚ) 3 :=
  isDFiniteOfOrder_of_le isDFiniteOfOrder_exp_one (by norm_num)

example : FiniteDimensional (RatFunc ℚ) (Submodule.span (RatFunc ℚ)
    (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] (exp ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩))) :=
  (isDFinite_iff_finiteDimensional _).1 ⟨1, isDFiniteOfOrder_exp_one⟩

example : Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ)
    (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] (exp ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩))) = 1 := by
  have hl := isLeast_finrank_span_iterate_derivative ⟨1, isDFiniteOfOrder_exp_one⟩
  have hle := hl.2 isDFiniteOfOrder_exp_one
  have hne : Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] (exp ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩))) ≠ 0 := fun h0 =>
    not_isDFiniteOfOrder_exp_zero (h0 ▸ hl.1)
  omega

example : IsDFinite (exp ℚ) := by
  refine (isDFinite_iff_exists_sum_eq_zero _).2
    ⟨2, fun j => if j = 0 then -1 else if j = 1 then 1 else 0, ⟨0, by norm_num, by simp⟩, ?_⟩
  simp [Finset.sum_range_succ, derivative_exp]

example : IsDFiniteOfOrder (0 : ℚ⟦X⟧) 0 :=
  ⟨fun _ => 1, one_ne_zero, by simp⟩

example (y : (ZMod 2)⟦X⟧) : IsDFiniteOfOrder y 2 :=
  isDFiniteOfOrder_of_charP 2 y

end MathlibExtTest.RingTheory.PowerSeries.DFinite
