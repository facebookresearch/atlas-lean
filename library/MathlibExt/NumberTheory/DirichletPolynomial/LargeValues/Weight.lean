/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Defs

/-!
# The smooth weight on $[1, 2]$

Basic properties of the smooth weight $w(x) = \psi(5(x - 1))\,\psi(5(2 - x))$, where $\psi$ is
the standard smooth transition function: $w$ is infinitely differentiable, takes values in
$[0, 1]$, vanishes outside $[1, 2]$, equals $1$ on $[6/5, 9/5]$, and each of its derivatives is
bounded. These include the properties asked of the weight fixed in
[Guth and Maynard, *New large value estimates for Dirichlet polynomials* (§3)][guth2024largevalues]:
smooth, nonnegative, supported on $[1, 2]$, with bounded derivatives and equal to $1$ on
$[6/5, 9/5]$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open scoped ContDiff

/-- **Smoothness of the weight.** The weight $w$ is infinitely differentiable on
$\mathbb{R}$. -/
public theorem contDiff_weight : ContDiff ℝ ∞ weight := by
  unfold weight
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- **Nonnegativity of the weight.** For every real $x$, $w(x) \ge 0$. -/
public theorem weight_nonneg (x : ℝ) : 0 ≤ weight x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- **The weight is at most one.** For every real $x$, $w(x) \le 1$. -/
public theorem weight_le_one (x : ℝ) : weight x ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

/-- **Vanishing of the weight outside $[1, 2]$.** If $x \notin [1, 2]$ then $w(x) = 0$. -/
public theorem weight_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc 1 2) : weight x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  unfold weight
  rcases hx with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 5 * (2 - x) ≤ 0), mul_zero]

/-- **Plateau of the weight.** If $6/5 \le x \le 9/5$ then $w(x) = 1$. -/
public theorem weight_eq_one {x : ℝ} (hx : x ∈ Set.Icc (6 / 5 : ℝ) (9 / 5)) : weight x = 1 := by
  obtain ⟨h₁, h₂⟩ := hx
  unfold weight
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **Support of the weight.** The closed support of $w$ is contained in $[1, 2]$. -/
public theorem tsupport_weight_subset : tsupport weight ⊆ Set.Icc 1 2 :=
  closure_minimal (fun _ hx => by_contra fun h => hx (weight_eq_zero_of_notMem h)) isClosed_Icc

/-- **Compact support of the weight.** The weight $w$ has compact support. -/
public theorem hasCompactSupport_weight : HasCompactSupport weight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_weight_subset)

/-- **Bounded derivatives of the weight.** For every $j \ge 0$ the $j$-th derivative
$w^{(j)}$ of the weight is bounded on $\mathbb{R}$. -/
public theorem exists_bound_iteratedDeriv_weight (j : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j weight x| ≤ C := by
  have hcs : HasCompactSupport (iteratedDeriv j weight) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1) (b := 2))
      fun x hx => ?_
    by_contra h
    refine hx ?_
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have : x ∉ Function.support (iteratedFDeriv ℝ j weight) := fun h' =>
      h (tsupport_weight_subset (support_iteratedFDeriv_subset j h'))
    rw [Function.notMem_support.mp this]
    rfl
  obtain ⟨C, hC⟩ :=
    (contDiff_weight.continuous_iteratedDeriv j (by simp)).bounded_above_of_compact_support hcs
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
