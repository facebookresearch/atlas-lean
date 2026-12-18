/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Roots outside an annulus

Each root outside the annulus contributes a factor of at least its radius ratio to a
product controlled by the squared Mahler measure. Using the constant coefficient makes the
estimate symmetric in small and large roots.

## References

* A. Granville, *The Distribution of Roots of a Polynomial*, §1, proof of Lemma 1.1, p. 2,
  <https://dms.umontreal.ca/~andrew/PDF/BiluI.pdf>.
-/

namespace Polynomial

private lemma prod_annulus (R : ℝ) (hR : 1 < R) (s : Multiset ℂ) :
    R ^ (s.filter (fun z ↦ ‖z‖ ≤ R⁻¹ ∨ R ≤ ‖z‖)).card * ‖s.prod‖ ≤
      (s.map (fun z ↦ max 1 ‖z‖)).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    let M := max 1 ‖z‖
    have h1 : 1 ≤ M := le_max_left ..
    have hz : ‖z‖ ≤ M := le_max_right ..
    have hM : 1 ≤ M^2 := by nlinarith [sq_nonneg (M-1)]
    have hbase : ‖z‖ ≤ M^2 := by
      nlinarith [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-1 by linarith)]
    have hpos : 0 < R := by linarith
    have hn : 0 ≤ R ^ (s.filter (fun z ↦ ‖z‖ ≤ R⁻¹ ∨ R ≤ ‖z‖)).card * ‖s.prod‖ := by positivity
    by_cases h : ‖z‖ ≤ R⁻¹ ∨ R ≤ ‖z‖
    · have hx : R * ‖z‖ ≤ M^2 := by
        rcases h with h | h
        · have := (le_div_iff₀ hpos).mp (show ‖z‖ ≤ 1/R by simpa using h)
          linarith
        · exact (mul_le_mul (h.trans hz) hz (norm_nonneg z) (by linarith)).trans_eq (sq M).symm
      simpa [Multiset.filter_cons,h,pow_succ,mul_pow,M,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul hx ih hn (sq_nonneg M)
    · simpa [Multiset.filter_cons,h,mul_pow,M,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul hbase ih hn (sq_nonneg M)

/-- **An annulus bound for the roots of a complex polynomial.**
Let $f$ be a complex polynomial of degree $d$ with coefficients $a_j$ and nonzero constant
coefficient. For $R>1$, let $k$ count with multiplicity the roots $z$ with $|z|\leq 1/R$
or $|z|\geq R$. Then $R^k|a_0 a_d|\leq(\sum_{j=0}^d|a_j|)^2$.

Source: A. Granville, *The Distribution of Roots of a Polynomial*, §1, root product inequality
preceding Lemma 1.1, p. 2, <https://dms.umontreal.ca/~andrew/PDF/BiluI.pdf>.
The finite counting bound, also valid trivially when the constant coefficient vanishes,
is derived here. -/
public theorem annulus_root_count_bound (f : ℂ[X]) (R : ℝ) (hR : 1 < R) :
    let k := (f.roots.filter (fun z ↦ ‖z‖ ≤ R⁻¹ ∨ R ≤ ‖z‖)).card
    R^k * ‖f.coeff 0 * f.leadingCoeff‖ ≤ (f.sum fun _ a ↦ ‖a‖)^2 := by
  intro k
  have he := (IsAlgClosed.splits f).coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hn : ‖f.coeff 0‖ = ‖f.leadingCoeff‖ * ‖f.roots.prod‖ := by rw [he]; simp
  have hi : R^k * ‖f.coeff 0 * f.leadingCoeff‖ ≤ f.mahlerMeasure^2 := by
    rw [norm_mul,hn,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,mul_pow]
    calc _ = ‖f.leadingCoeff‖^2 * (R^k * ‖f.roots.prod‖) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (prod_annulus R hR _) (sq_nonneg _)
  exact hi.trans (pow_le_pow_left₀ f.mahlerMeasure_nonneg f.mahlerMeasure_le_sum_norm_coeff _)

end Polynomial
