/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialLimOne
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Zero of the actual polynomial multiplication-by-X inverse limit

A coherent polynomial sequence obeys \(a_n=Xa_{n+1}\). Its constant
coefficients are zero, and its successor coefficient at degree \(k+1\) is
the coefficient at degree \(k\) of the next polynomial. Induction kills every
coefficient over any commutative coefficient ring.

Applying this to the actual chosen-limit legs proves that the original
polynomial left-tower limit is a zero object. No domain, Noetherian or
flatness hypothesis is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.SequentialPolynomial

variable (R : Type uR) [CommRing R]

/-- **All coefficients of a homogeneous polynomial tower sequence vanish.**
For any \(a:\mathbb N\to R[X]\) with \(a_n=Xa_{n+1}\), each coefficient
\((a_n)_k\) is zero. The coefficient ring is arbitrary commutative.

Source: derived here. -/
theorem homogeneous_coeff_zero (a : ℕ → Polynomial R)
    (ha : ∀ n, a n = Polynomial.X * a (n + 1)) (k n : ℕ) : (a n).coeff k = 0 := by
  have h : ∀ k n, (a n).coeff k = 0 := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [ha n, Polynomial.coeff_X_mul_zero]
    | succ k ih =>
      intro n
      rw [ha n, Polynomial.coeff_X_mul]
      exact ih (n + 1)
  exact h k n

/-- **Every homogeneous polynomial component is zero.** Under the same
actual recurrence over arbitrary commutative \(R\), polynomial extensionality
gives \(a_n=0\) at every index.

Source: derived here. -/
theorem homogeneous_sequence_zero (a : ℕ → Polynomial R)
    (ha : ∀ n, a n = Polynomial.X * a (n + 1)) (n : ℕ) : a n = 0 := by
  apply Polynomial.ext
  intro k
  simpa using homogeneous_coeff_zero R a ha k n

/-- **The actual multiplication-by-X polynomial inverse limit is zero.**
For the original tower of regular \(R[X]\)-modules with successor map \(X\),
its chosen limit is a zero object. The native limit legs obey the homogeneous
recurrence, so all their values vanish coefficient by coefficient.

Source: derived here. -/
theorem polynomialTowerLimit_isZero : IsZero (limit (tower R)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (sequentialLimitToProduct (tower R))).mp
  rw [Category.id_comp, zero_comp]
  apply Pi.hom_ext
  intro n
  rw [sequentialLimitToProduct_π, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a : ℕ → Polynomial R := fun n => (limit.π (tower R) (op n)).hom x
  have ha : ∀ n, a n = Polynomial.X * a (n + 1) := by
    intro n
    have hw := limit.w (tower R) (homOfLE (Nat.le_succ n)).op
    rw [tower_transition] at hw
    have hv := congrArg (fun f : limit (tower R) ⟶ regular R => f.hom x) hw
    change Polynomial.X * a (n + 1) = a n at hv
    exact hv.symm
  exact homogeneous_sequence_zero R a ha n

end CategoryTheory.Limits.SequentialPolynomial
