/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Rayleigh difference of a polynomial

The difference is a polynomial, not its value at a point. Neither distinct indices nor
multiaffinity are required.
-/

namespace MixedRayleigh

open MvPolynomial

/-- For a polynomial $f$ in $n$ variables over a commutative ring, the Rayleigh difference
at indices $i,j$ is $\Delta_{ij}(f)=(\partial_i f)(\partial_j f)-f\partial_i(\partial_j f)$,
where the derivatives are formal. The indices may coincide. This extends the real and complex
formulas to arbitrary commutative rings.

Source: [Petter Brändén, *Polynomials with the half-plane property and matroid theory*
(arXiv:math/0605678v4, 9 May 2007, §5, definition immediately before Theorem 5.6 and its use
for real polynomials in that theorem, p. 9)][branden2007halfplanev4] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Algebra/MvPolynomial/PDeriv.lean, line 60, MvPolynomial.pderiv for formal partial
differentiation)][mathlib-v4-36-0]. -/
@[expose] public noncomputable def difference {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (i j : Fin n) : MvPolynomial (Fin n) K :=
  pderiv i f * pderiv j f - f * pderiv i (pderiv j f)

/-- For complex and real polynomials $f$ in $n \ge 1$ variables, the Rayleigh difference
$(\partial_i f)(\partial_j f)-f\partial_i(\partial_j f)$ is symmetric in $i,j$. At $i=j$
it is $(\partial_i f)^2-f\partial_i^2 f$. Extending real coefficients to the complex numbers
commutes with taking the difference.
The hypothesis `_hn` retains the stated range but already follows from having `i : Fin n`.
The diagonal formula uses `pow_two`, symmetry uses `mul_comm` and `MvPolynomial.pderiv_comm`,
and coefficient extension uses `map_sub`, `map_mul` and `MvPolynomial.pderiv_map`.

Source: [Petter Brändén, *Polynomials with the half-plane property and matroid theory*
(arXiv:math/0605678v4, 9 May 2007, §5, definition immediately before Theorem 5.6 and its use
for real polynomials in that theorem, p. 9)][branden2007halfplanev4] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Algebra/MvPolynomial/PDeriv.lean, line 60, MvPolynomial.pderiv for formal partial
differentiation)][mathlib-v4-36-0]. -/
public theorem rules {n : ℕ} (_hn : 1 ≤ n) (i j : Fin n) (f : MvPolynomial (Fin n) ℂ)
    (g : MvPolynomial (Fin n) ℝ) :
    difference f i j = pderiv i f * pderiv j f - f * pderiv i (pderiv j f) ∧
    difference g i j = pderiv i g * pderiv j g - g * pderiv i (pderiv j g) ∧
    difference f i i = (pderiv i f) ^ 2 - f * pderiv i (pderiv i f) ∧
    difference g i i = (pderiv i g) ^ 2 - g * pderiv i (pderiv i g) ∧
    difference f i j = difference f j i ∧ difference g i j = difference g j i ∧
    MvPolynomial.map (algebraMap ℝ ℂ) (difference g i j) =
      difference (MvPolynomial.map (algebraMap ℝ ℂ) g) i j := by
  refine ⟨rfl, rfl, by rw [pow_two]; rfl, by rw [pow_two]; rfl, ?_, ?_, ?_⟩
  · unfold difference
    rw [mul_comm (pderiv i f), pderiv_comm i j]
  · unfold difference
    rw [mul_comm (pderiv i g), pderiv_comm i j]
  · simp only [difference, map_sub, map_mul, pderiv_map]

end MixedRayleigh
