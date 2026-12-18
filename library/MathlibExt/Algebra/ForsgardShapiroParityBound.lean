/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to the Forsgård–Shapiro parity bound

Multiplying the published degree-15 counterexample by `720720` gives
`(X + 1)^13 (38 X² - 89 X + 83)`. Its coefficients are positive, and the only negative
coefficient differences are at indices `8`, `9`, and `10`. The remaining indices undergo
eleven parity changes. The quadratic factor is positive on the real line, so the roots
are thirteen copies of `-1`.

## References

* O. Katkova, B. Shapiro and A. Vishnyakova, *In search of Newton-type inequalities*,
  J. Math. Anal. Appl. 538 (2024), 128349, §5, <https://doi.org/10.1016/j.jmaa.2024.128349>.

Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 10 (J. Forsgård, B. Shapiro). UnsolvedMath record UM-02200015
(`AMR-021-0015`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted

open Polynomial

/-- The differences `c_k = a_k² - a_{k-1} a_{k+1}` of the coefficients `a_k` of `f`, with the
convention `a_{-1} = a_{n+1} = 0` (`n = deg f`; `Polynomial.coeff` vanishes above the degree). -/
noncomputable def coeffDifference (f : ℝ[X]) (k : ℕ) : ℝ :=
  f.coeff k ^ 2 - (if k = 0 then 0 else f.coeff (k - 1)) * f.coeff (k + 1)

/-- The increasing list `k_1 < k_2 < ⋯ < k_m` of the indices `0 ≤ k ≤ deg f` with `c_k ≥ 0`. -/
noncomputable def nonnegDifferenceIndices (f : ℝ[X]) : List ℕ :=
  ((Finset.range (f.natDegree + 1)).filter fun k => 0 ≤ coeffDifference f k).sort (· ≤ ·)

/-- `v(f)`: the number of changes in the parity sequence `k_1 mod 2, …, k_m mod 2`, i.e. the
number of consecutive pairs of `nonnegDifferenceIndices f` with different parities. -/
noncomputable def parityChanges (f : ℝ[X]) : ℕ :=
  let l := nonnegDifferenceIndices f
  ((l.zip l.tail).filter fun q => q.1 % 2 ≠ q.2 % 2).length

/-- Forsgård–Shapiro's unweighted bound (Shapiro, Conjecture 10): every real polynomial
`f = ∑_{k=0}^{n} a_k z^k` with all coefficients `a_0, …, a_n` positive has at most `v(f)` real
zeros, counted with multiplicity (`f.roots` is the multiset of real roots). -/
def forsgardShapiroParityBound : Prop :=
  ∀ f : ℝ[X], (∀ k ≤ f.natDegree, 0 < f.coeff k) → Multiset.card f.roots ≤ parityChanges f

private noncomputable def linear : ℝ[X] := X + C 1

private noncomputable def quadratic : ℝ[X] := C 38 * X ^ 2 - C 89 * X + C 83

private noncomputable def counterexample : ℝ[X] := linear ^ 13 * quadratic

private theorem coeff_counterexample (k : ℕ) :
    counterexample.coeff k =
      (if 2 ≤ k then (38 : ℝ) * (13 : ℕ).choose (k - 2) else 0) -
        (if 1 ≤ k then (89 : ℝ) * (13 : ℕ).choose (k - 1) else 0) +
        (83 : ℝ) * (13 : ℕ).choose k := by
  have form : counterexample = (C 38 * linear ^ 13) * X ^ 2 -
      (C 89 * linear ^ 13) * X ^ 1 + C 83 * linear ^ 13 := by
    dsimp only [counterexample, quadratic]
    ring
  rw [form]
  simp only [coeff_add, coeff_sub, coeff_mul_X_pow', coeff_C_mul, linear,
    coeff_X_add_C_pow, one_pow, one_mul]

private theorem natDegree_counterexample : counterexample.natDegree = 15 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h2 : 2 ≤ k := by omega
    have h1 : 1 ≤ k := by omega
    simp [coeff_counterexample, h2, h1,
      Nat.choose_eq_zero_of_lt (by omega : 13 < k - 2),
      Nat.choose_eq_zero_of_lt (by omega : 13 < k - 1),
      Nat.choose_eq_zero_of_lt (by omega : 13 < k)]
  · apply le_natDegree_of_ne_zero
    norm_num [coeff_counterexample, Nat.choose]

/--
The checked counterexample is the positive rescaling `720720 Q_15`. Lean computes eleven
parity changes and thirteen real roots counted with multiplicity for this rescaling. The
higher-degree family below is a result of the cited paper, not part of this formalization.

Resolved false: Katkova, Shapiro and Vishnyakova's polynomial `Q_15 = (x + 1)^13 (19 x² / 360360 -
89 x / 720720 + 83 / 720720)` has positive coefficients and 13 real zeros counted with multiplicity
(the quadratic factor has negative discriminant), while the indices 8, 9, 10 have `c_k < 0`, so
`v(Q_15) ≤ 11`. Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly...,
Arnold Math. J. 1 (2015), arXiv:1503.05295, Conjecture 10 (J. Forsgård, B. Shapiro); resolution: O.
Katkova, B. Shapiro and A. Vishnyakova, In search of Newton-type inequalities, J. Math. Anal. Appl.
538 (2024), 128349, DOI 10.1016/j.jmaa.2024.128349, arXiv:2403.12200, §5, counterexample to their
Conjecture 3 (= Conjecture 10 of Shapiro's list): Q_15(x) = (x + 1)^13 (19/360360 x² - 89/720720 x +
83/720720) has positive coefficients and 13 real roots, while q_8, q_9, q_10 < 1 (q_k =
a_k²/(a_{k-1} a_{k+1})) remove the indices 8, 9, 10 from the sequence, so v(Q_15) ≤ 11; the iterated
primitives Q_n give counterexamples in every degree n > 15, https://arxiv.org/abs/2403.12200.
-/
public theorem forsgardShapiroParityBound_refuted : ¬ forsgardShapiroParityBound := by
  classical
  intro h
  have positive : ∀ k ≤ counterexample.natDegree, 0 < counterexample.coeff k := by
    intro k hk
    rw [natDegree_counterexample] at hk
    interval_cases k <;> norm_num [coeff_counterexample, Nat.choose]
  have good : ((Finset.range 16).filter fun k => 0 ≤ coeffDifference counterexample k) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} : Finset ℕ) := by
    ext k
    by_cases hk : k < 16
    · interval_cases k <;> norm_num [Finset.mem_filter, coeffDifference,
        coeff_counterexample, Nat.choose]
    · have hmiss : k ∉ ({0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      simp [Finset.mem_filter, hk, hmiss]
  have hparity : parityChanges counterexample = 11 := by
    unfold parityChanges
    dsimp only
    rw [nonnegDifferenceIndices, natDegree_counterexample, good]
    let indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15]
    have hset : indices.toFinset = ({0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} : Finset ℕ) := by
      decide
    have hsort : indices.toFinset.sort (· ≤ ·) = indices :=
      (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
    rw [← hset, hsort]
    decide
  have hqpos (x : ℝ) : 0 < quadratic.eval x := by
    simp only [quadratic, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    nlinarith [sq_nonneg (76 * x - 89)]
  have hq : quadratic ≠ 0 := by
    intro hzero
    simpa [hzero] using hqpos 0
  have hqroots : quadratic.roots = 0 :=
    (roots_eq_zero_iff_not_isRoot hq).mpr fun x hx => (ne_of_gt (hqpos x)) hx
  have hl : linear ≠ 0 := X_add_C_ne_zero 1
  have hroots : counterexample.roots.card = 13 := by
    change (linear ^ 13 * quadratic).roots.card = 13
    have hr : linear.roots = {(-1 : ℝ)} := roots_X_add_C 1
    rw [roots_mul (mul_ne_zero (pow_ne_zero _ hl) hq), roots_pow, hr, hqroots]
    simp
  have claimed := h counterexample positive
  omega

end MathlibExt.Algebra.ForsgardShapiroParityBoundAMR21Problem0015Wanted
