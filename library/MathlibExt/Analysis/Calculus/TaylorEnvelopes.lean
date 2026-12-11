/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial bounds on a right neighborhood -/

public section

open Polynomial Set
open scoped Topology

namespace RealAnalysis

-- Realize the Taylor approximation as an ordinary polynomial, keeping its degree bound.
private theorem exists_taylor_poly (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    ∃ T : ℝ[X], T.natDegree ≤ n ∧ ∀ x, T.eval x = taylorWithinEval f n univ a x := by
  let c (k : ℕ) := (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f univ a
  refine ⟨∑ k ∈ Finset.range (n + 1), C (c k) * (X - C a) ^ k, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_le _ _).trans (by simpa using Finset.mem_range_succ_iff.mp hk)
  · intro x
    rw [eval_finsetSum, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
    ring

/-- **Polynomial bounds with a prescribed gap to the right of a point.**
For an $n$-times continuously differentiable real function $f$, a real point $a$, and any
$w>0$, there are two real polynomials of degree exactly $n$ that bound $f$ from below and
above on some nontrivial closed interval starting at $a$. Their difference as polynomials
is $w(X-a)^n$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §4.3, Exercise 4.3.4, p. 174, for some nonnegative gap coefficient. The version with
an arbitrarily prescribed positive coefficient is derived here. -/
theorem exists_polynomial_envelopes_of_contDiff {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (a : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ P Q : ℝ[X], P.degree = n ∧ Q.degree = n ∧ Q - P = C w * (X - C a) ^ n ∧
      ∃ ε > 0, ∀ x ∈ Icc a (a + ε), P.eval x ≤ f x ∧ f x ≤ Q.eval x := by
  classical
  obtain ⟨T, hT, hEval⟩ := exists_taylor_poly f a n
  -- An asymmetric split avoids canceling the leading term of either bound, even at order zero.
  obtain ⟨c, hc, havoid⟩ := (Ioo_infinite hw).exists_notMem_finset {T.coeff n, T.coeff n + w}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at havoid
  let B : ℝ[X] := (X - C a) ^ n
  have hB : B.natDegree = n := by simp [B]
  have hcoeff : B.coeff n = 1 := hB ▸ ((monic_X_sub_C a).pow n).coeff_natDegree
  have hdeg (v : ℝ) (hv : T.coeff n + v ≠ 0) : (T + C v * B).degree = n := by
    apply degree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_degree_le.mp
      exact (natDegree_add_le _ _).trans (max_le hT ((natDegree_C_mul_le _ _).trans hB.le))
    · simpa only [coeff_add, coeff_C_mul, hcoeff, mul_one] using hv
  have h₁ : T.coeff n + -c ≠ 0 := by intro h; exact havoid.1 (by linarith)
  have h₂ : T.coeff n + (w - c) ≠ 0 := by intro h; exact havoid.2 (by linarith)
  refine ⟨T + C (-c) * B, T + C (w - c) * B, hdeg _ h₁, hdeg _ h₂, ?_, ?_⟩
  · rw [map_sub, map_neg]
    dsimp only [B]
    ring
  · have hd : 0 < min c (w - c) := lt_min hc.1 (sub_pos.mpr hc.2)
    obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp ((taylor_isLittleO_univ
      (x₀ := a) hf).bound hd)
    refine ⟨r / 2, half_pos hr, fun x hx => ?_⟩
    have hxa := sub_nonneg.mpr hx.1
    have hdist : dist x a < r := by rw [Real.dist_eq, abs_of_nonneg hxa]; linarith [hx.2]
    have hb := hlocal hdist
    simp only [Real.norm_eq_abs, ← hEval, abs_of_nonneg (pow_nonneg hxa n)] at hb
    have hh := abs_le.mp hb
    have hleft := mul_le_mul_of_nonneg_right (min_le_left c (w - c)) (pow_nonneg hxa n)
    have hright := mul_le_mul_of_nonneg_right (min_le_right c (w - c)) (pow_nonneg hxa n)
    simp only [B, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, neg_mul]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

end RealAnalysis
