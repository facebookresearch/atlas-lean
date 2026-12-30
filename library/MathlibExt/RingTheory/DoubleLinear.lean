/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.VecNotation

/-!
# Two monic linear factorizations of the square of an indeterminate

`DoubleLinear.products` shows that over a ring with a nonzero square-zero element, a complete
factorization into monic linear factors need not be unique up to permutation.
-/

open Polynomial

namespace DoubleLinear

/-- **Two factorizations of $X^2$.** Let $A$ be a commutative ring with identity and let
$\delta \ne 0$ in $A$ satisfy $\delta^2 = 0$. In $A[X]$, both $X \cdot X$ and
$(X + \delta)(X - \delta)$ factor $X^2$ into monic polynomials of degree one. The second pair
is not a permutation of the first, even if $\delta = -\delta$.

Source: T. Ekedahl and D. Laksov, *Splitting algebras, symmetric functions and Galois theory*,
J. Algebra Appl. 4 (2005), 59–75. In arXiv:math/0211125v1, §1.1, p. 3, for the conventions and
Remark 1.4, p. 4, for the square-zero example (not read; unverified) -/
public theorem products {A : Type*} [CommRing A] (δ : A) (hne : δ ≠ 0) (hs : δ ^ 2 = 0) :
    (X : A[X]) ^ 2 = X * X ∧ (X : A[X]) ^ 2 = (X + C δ) * (X - C δ) ∧
    (X + C δ).Monic ∧ (X - C δ).Monic ∧ (X + C δ).natDegree = 1 ∧ (X - C δ).natDegree = 1 ∧
    ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i,
      (![X + C δ, X - C δ] : Fin 2 → A[X]) i = ![X, X] (σ i) := by
  have : Nontrivial A := ⟨δ, 0, hne⟩
  refine ⟨pow_two _, ?_, monic_X_add_C δ, monic_X_sub_C δ, natDegree_X_add_C δ,
    natDegree_X_sub_C δ, ?_⟩
  · rw [← sq_sub_sq, ← map_pow, hs, map_zero, sub_zero]
  · rintro ⟨σ, hσ⟩
    have hX : ∀ j : Fin 2, (![X, X] : Fin 2 → A[X]) j = X := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    have he : X + C δ = X := (hσ 0).trans (hX (σ 0))
    exact hne (C_eq_zero.mp (add_eq_left.mp he))

end DoubleLinear
