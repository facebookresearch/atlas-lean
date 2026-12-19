/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Vandermonde divisibility for square roots of a common residue
-/

namespace Int
open Finset Matrix Polynomial
open scoped Polynomial

/-- **Vandermonde divisibility for quadratic roots.**
Suppose $x_0,\ldots,x_{k-1}$ are integers and $b$ divides $x_i^2-a$ for every $i$. Then
$b^{\sum_{j=0}^{k-1}\lfloor j/2\rfloor}$ divides the product of $x_j-x_i$ over $i<j$.
Neither coprimality nor distinctness is required for this divisibility.

Source: J. Cilleruelo and A. Granville, [*Lattice points on circles, squares in arithmetic progressions and sumsets of squares*](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf), §4, Theorem 11, second proof, p. 8. -/
public theorem quad_roots_dvd_vandermonde {k : ℕ} (x : Fin k → ℤ) {a b : ℤ}
    (h : ∀ i, b ∣ x i ^ 2 - a) :
    b ^ (∑ j : Fin k, j.val / 2) ∣ ∏ i : Fin k, ∏ j ∈ Ioi i, (x j - x i) := by
  classical
  choose r hr using h
  let f (j : Fin k) : ℤ[X] := (X^2-C a)^(j.val/2) * X^(j.val%2)
  have hm (j : Fin k) : (f j).Monic := ((monic_X_pow_sub_C a (by decide : 2 ≠ 0)).pow _).mul
    (monic_X_pow _)
  have hd (j : Fin k) : (f j).natDegree = j.val := by
    dsimp [f]
    rw [natDegree_mul (pow_ne_zero _ (monic_X_pow_sub_C a (by decide : 2 ≠ 0)).ne_zero)
      (pow_ne_zero _ X_ne_zero), natDegree_pow, natDegree_X_pow_sub_C, natDegree_X_pow]; omega
  let M : Matrix (Fin k) (Fin k) ℤ := of fun i j => r i^(j.val/2) * x i^(j.val%2)
  let D := diagonal (fun j : Fin k => b^(j.val/2))
  have he : (of fun i j => (f j).eval (x i)) = M * D := by
    ext i j; rw [Matrix.mul_diagonal]; simp only [M, f, of_apply, eval_mul, eval_pow,
      eval_sub, eval_X, eval_C, hr, mul_pow]; ring
  rw [← det_vandermonde, det_eval_matrixOfPolynomials_eq_det_vandermonde x f hd hm,
    he, det_mul, det_diagonal, prod_pow_eq_pow_sum]
  exact dvd_mul_left ..

/-- **Spacing of three roots of a quadratic congruence.**
For integers $x<y<z$ with their squares congruent to the same residue $a$ modulo $b$, where
$b>0$, $4b\le(z-x)^3$. This includes singular residues and even moduli. The hypothesis $b>0$
matches the positive modulus of the source; the proof does not use it, since the bound is
immediate for $b\le 0$.

Source: J. Cilleruelo and A. Granville, [*Lattice points on circles, squares in arithmetic progressions and sumsets of squares*](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf), §4, Theorem 11, second proof, p. 8. The factor four in the three-point estimate is derived here by bounding the gap product. -/
public theorem three_square_roots_spacing {a b x y z : ℤ} (_hb : 0 < b) (hxy : x < y) (hyz : y < z)
    (hx : b ∣ x ^ 2 - a) (hy : b ∣ y ^ 2 - a) (hz : b ∣ z ^ 2 - a) : 4 * b ≤ (z - x) ^ 3 := by
  obtain ⟨r,hr⟩ := hx; obtain ⟨s,hs⟩ := hy; obtain ⟨t,ht⟩ := hz
  have hprod : b ∣ (y-x)*(z-x)*(z-y) := by
    refine ⟨(y-x)*(t-r)-(z-x)*(s-r), ?_⟩
    linear_combination (y-x)*ht-(z-x)*hs+(z-y)*hr
  have hbound := Int.le_of_dvd (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hxy.trans hyz)))
    (sub_pos.mpr hyz)) hprod
  nlinarith [mul_nonneg (sq_nonneg ((y-x)-(z-y))) (sub_nonneg.mpr (hxy.trans hyz).le)]

end Int
