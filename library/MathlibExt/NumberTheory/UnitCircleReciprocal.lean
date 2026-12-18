/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Minpoly.Field

/-!
# A unit-circle root forces reciprocity

Conjugation exchanges inversion and complex conjugation on the unit circle. A rational
polynomial having such a root therefore shares a root with its reversal. Irreducibility
and evaluation at the two rational points $1$ and $-1$ fix the scalar and force even degree.

## References

* K. Conrad, *Roots on a circle*, Theorem 1.1, p. 2,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/numbersoncircle.pdf>.
-/

namespace Polynomial

/-- **A unit-circle root forces reciprocity and even degree.**
Let $f$ be an irreducible polynomial over the rationals, of degree $n>1$. If $z$ is a
complex root of $f$ with absolute value one, then reversing the coefficients of $f$
leaves it unchanged, and $n$ is even.

Source: K. Conrad, *Roots on a circle*, Theorem 1.1, p. 2,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/numbersoncircle.pdf>. -/
public theorem reciprocal_even_of_unit_circle_root {f : ℚ[X]} (hf : Irreducible f)
    (hd : 1 < f.natDegree) {z : ℂ} (hz : ‖z‖ = 1) (hr : aeval z f = 0) :
    f.reverse = f ∧ Even f.natDegree := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let σ := (starRingEnd ℂ).toRatAlgHom
  have hinv : aeval z⁻¹ f = 0 := by
    rw [Complex.inv_eq_conj hz]; change aeval (σ z) f = 0
    rw [aeval_algHom_apply,hr,map_zero]
  let _ := invertibleOfNonzero (inv_ne_zero hz0)
  have hrev : aeval z f.reverse = 0 := by
    have h := (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ f).mpr hinv
    simpa only [invOf_eq_inv,inv_inv,← aeval_def] using h
  obtain ⟨u,hu⟩ := associated_of_dvd_of_natDegree_le
    ((hf.dvd_iff_aeval_eq_zero hr).mp hrev) (mt reverse_eq_zero.mp hf.ne_zero)
    f.reverse_natDegree_le
  obtain ⟨c,hc⟩ : ∃ c : ℚ, (u : ℚ[X]) = C c :=
    ⟨_,eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)⟩
  rw [hc] at hu
  have h1 : f.eval 1 ≠ 0 := hf.not_isRoot_of_natDegree_ne_one hd.ne'
  have hneg : f.eval (-1) ≠ 0 := hf.not_isRoot_of_natDegree_ne_one hd.ne'
  let _ := invertibleOfNonzero (one_ne_zero : (1 : ℚ) ≠ 0)
  have eval1 : f.reverse.eval 1 = f.eval 1 := by
    simpa [invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℚ) (1 : ℚ) f
  have hu1 := congrArg (eval 1) hu
  rw [eval_mul,eval_C,eval1] at hu1
  have hc1 : c = 1 := by apply mul_left_cancel₀ h1; simpa using hu1
  have hs : f.reverse = f := by simpa [hc1] using hu.symm
  let _ := invertibleOfNonzero (by norm_num : (-1 : ℚ) ≠ 0)
  have heval : f.eval (-1) * (-1)^f.natDegree = f.eval (-1) := by
    simpa [hs,invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℚ) (-1 : ℚ) f
  refine ⟨hs,(neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1)).mp ?_⟩
  apply mul_left_cancel₀ hneg; simpa using heval

end Polynomial
