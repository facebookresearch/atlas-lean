/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The logarithmic gradient of a symmetric polynomial on the diagonal

For a polynomial in $d \ge 1$ variables that is unchanged by every permutation of its variables,
the partial derivatives in the different variables agree at each point of the diagonal. So at a
diagonal point $(w, \dots, w)$ the logarithmic gradient $(w\,\partial_1 Q, \dots, w\,\partial_d Q)$
is a multiple of the all-ones vector. The source states this for complex polynomials at a root $w$
of the diagonal restriction $t \mapsto Q(t, \dots, t)$, and uses it to find critical points for the
direction of the main diagonal.

## Main results

* `diagonal_logGradient_eq_smul_one`: on the diagonal, the logarithmic gradient of a symmetric
  polynomial is its first entry times the all-ones vector.

## Implementation notes

The transposition of the first variable and the `j`th leaves a symmetric polynomial unchanged
and fixes every diagonal point, so it carries the partial derivative in the first variable to the
partial derivative in the `j`th one at such a point. The argument needs no assumption that `w` is
a root of the diagonal restriction, and works over any commutative ring.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§13.7, p. 451)][pemantle2024acsv]
-/

@[expose] public section

namespace MathlibExt.RingTheory.MvPolynomial

open _root_.MvPolynomial

variable {R : Type*} [CommRing R] {d : ℕ}

-- A symmetric polynomial has the same partial derivative in every variable on the diagonal.
private theorem eval_pderiv_diagonal_eq {Q : _root_.MvPolynomial (Fin d) R}
    (hQ : Q.IsSymmetric) (w : R) (i j : Fin d) :
    eval (fun _ => w) (pderiv j Q) = eval (fun _ => w) (pderiv i Q) := by
  have h := pderiv_rename (Equiv.swap i j).injective i Q
  rw [hQ (Equiv.swap i j), Equiv.swap_apply_left] at h
  rw [h, eval_rename]
  rfl

/-- **Logarithmic gradient of a symmetric polynomial on the diagonal.** Let $R$ be a commutative
ring, such as $\mathbb C$, let $d \ge 1$, and let $Q \in R[z_1, \dots, z_d]$ be symmetric under all
permutations of the variables. For every $w \in R$, put $\boldsymbol w = (w, \dots, w)$. Then the
logarithmic gradient of $Q$ at $\boldsymbol w$ is a multiple of the all-ones vector:

$$\bigl(w_1\,\partial_1 Q(\boldsymbol w), \dots, w_d\,\partial_d Q(\boldsymbol w)\bigr)
  = w\,\partial_1 Q(\boldsymbol w)\,(1, \dots, 1).$$

In particular this holds when $w$ is a root of the diagonal restriction
$\delta_Q(t) = Q(t, \dots, t)$. The multiple may be zero.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§13.7, p. 451)][pemantle2024acsv], which states it for complex polynomials at a diagonal point
whose common coordinate is a root of $\delta_Q$; the form over any commutative ring and without the
root condition is derived here. -/
theorem diagonal_logGradient_eq_smul_one (hd : 0 < d) {Q : _root_.MvPolynomial (Fin d) R}
    (hQ : Q.IsSymmetric) (w : R) :
    (fun j => w * eval (fun _ => w) (pderiv j Q)) =
      (w * eval (fun _ => w) (pderiv ⟨0, hd⟩ Q)) • fun _ => (1 : R) := by
  funext j
  simp [eval_pderiv_diagonal_eq hQ w ⟨0, hd⟩ j]

end MathlibExt.RingTheory.MvPolynomial
