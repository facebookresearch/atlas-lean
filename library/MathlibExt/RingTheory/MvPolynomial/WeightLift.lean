/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Weight homogenization of a polynomial

Adjoin one variable of weight one to a polynomial over a field. Each term acquires just enough
powers of the new variable to reach the largest weight in the original support.

## Main declarations

* `MathlibExt.RingTheory.MvPolynomial.WeightLift.lift` gives the homogenization in a univariate
  polynomial ring over the original multivariate ring.
* `MathlibExt.RingTheory.MvPolynomial.WeightLift.degree_spec` identifies the maximum and the
  weight of every lifted term.
* `MathlibExt.RingTheory.MvPolynomial.WeightLift.coeff_lift` recovers the weighted homogeneous
  components as coefficients in the new variable.
* `MathlibExt.RingTheory.MvPolynomial.WeightLift.eval_one_lift` recovers the input polynomial.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.MvPolynomial.WeightLift

open _root_.MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Weight homogenization of a nonzero polynomial `p` in `n` variables over a field, for
positive integer weights `w`. If $d$ is the maximum of $w(u)=\sum_i w_i u_i$ over the support,
replace each term $c_u x^u$ by $c_u x^u t^{d-w(u)}$. Here `Polynomial.X` is $t$ of weight one.
The sum itself needs neither proof: `_hw` restricts the grading to positive weights and `_hp`
ensures the maximum is taken over a nonempty support.

Source: [Winfried Bruns and Aldo Conca, *Gröbner bases and determinantal ideals: An introduction*
(in *Commutative Algebra, Singularities and Computer Algebra*, Kluwer, 2003, 9–66, §3, the grading
on p. 24 and the definition before (2) on p. 27)][bruns2003groebner] (not read; unverified). -/
def lift (w : Fin n → ℕ) (_hw : ∀ i, 0 < w i) (p : MvPolynomial (Fin n) K) (_hp : p ≠ 0) :
    Polynomial (MvPolynomial (Fin n) K) :=
  ∑ u ∈ p.support, Polynomial.C (monomial u (p.coeff u)) *
    Polynomial.X ^ (p.weightedTotalDegree w - Finsupp.weight w u)

/-- For a nonzero polynomial over a field and natural weights, the weighted total degree is
the greatest dot product on the exponents with nonzero coefficients. For every supported
term, adding its exponent of the variable of weight one gives that degree. This uses
`Finsupp.weight_eq_sum`, `Finset.exists_mem_eq_sup` and `MvPolynomial.le_weightedTotalDegree`. -/
lemma degree_spec (w : Fin n → ℕ) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    IsGreatest ((fun u : Fin n →₀ ℕ => ∑ i, w i * u i) '' {u | p.coeff u ≠ 0})
      (p.weightedTotalDegree w) ∧
    ∀ u ∈ p.support, (∑ i, w i * u i) + (p.weightedTotalDegree w - Finsupp.weight w u) =
      p.weightedTotalDegree w := by
  have dot (u : Fin n →₀ ℕ) : Finsupp.weight w u = ∑ i, w i * u i := by
    simp [Finsupp.weight_eq_sum, mul_comm]
  obtain ⟨u, hu, hd⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (Finsupp.weight w)
  refine ⟨⟨⟨u, mem_support_iff.mp hu, (dot u).symm.trans hd.symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (dot v).symm.le.trans (le_weightedTotalDegree w (mem_support_iff.mpr hv))
  · intro v hv
    rw [← dot]
    exact Nat.add_sub_of_le (le_weightedTotalDegree w hv)

/-- For positive integral weights and a nonzero polynomial over a field, the coefficient of
$t^k$ in the lift is the component of weight $d-k$ for $k\le d$, and zero for $k>d$, where
$d$ is the weighted total degree. This identifies the coefficients with the sums in
`MvPolynomial.weightedHomogeneousComponent_apply` via `Polynomial.coeff_C_mul_X_pow`. -/
lemma coeff_lift (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : MvPolynomial (Fin n) K)
    (hp : p ≠ 0) (k : ℕ) :
    (lift w hw p hp).coeff k = if k ≤ p.weightedTotalDegree w then
      weightedHomogeneousComponent w (p.weightedTotalDegree w - k) p else 0 := by
  simp only [lift, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split
  next hk =>
    rw [weightedHomogeneousComponent_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h := le_weightedTotalDegree w hu
    have he : k = p.weightedTotalDegree w - Finsupp.weight w u ↔
        Finsupp.weight w u = p.weightedTotalDegree w - k := by omega
    simp only [he]
  next hk =>
    refine Finset.sum_eq_zero fun u _ => ?_
    exact ite_eq_right (by omega)

/-- For positive integer weights and a nonzero polynomial over a field, setting the new
variable to one recovers the original polynomial, by `Polynomial.eval_finsetSum` and
`MvPolynomial.support_sum_monomial_coeff`. -/
lemma eval_one_lift (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (p : MvPolynomial (Fin n) K)
    (hp : p ≠ 0) : (lift w hw p hp).eval 1 = p := by
  rw [lift, Polynomial.eval_finsetSum]
  simp

end MathlibExt.RingTheory.MvPolynomial.WeightLift
