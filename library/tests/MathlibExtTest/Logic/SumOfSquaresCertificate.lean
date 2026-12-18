/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.SumOfSquaresCertificate

namespace MathlibExt.Logic.SumOfSquaresCertificateTest

open MathlibExt.Logic.SumOfSquaresCertificateWanted

-- The zero polynomial has a certificate of every degree: take no squares and zero multipliers.
example (n m t d : ℕ) (P : Fin m → MvPolynomial (Fin n) ℝ) (Q : Fin t → MvPolynomial (Fin n) ℝ) :
    (sum_of_squares_certificate n m t P Q).val d 0 := by
  refine ((sum_of_squares_certificate n m t P Q).property d 0).mpr
    ⟨0, Fin.elim0, fun _ => 0, fun _ k => k.elim0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · simp
  · intro k
    exact k.elim0
  · intro _ k
    exact k.elim0
  · intro i h
    simp at h

-- A certificate yields the polynomial identity it records.
example (n m t d : ℕ) (P : Fin m → MvPolynomial (Fin n) ℝ) (Q : Fin t → MvPolynomial (Fin n) ℝ)
    (r : MvPolynomial (Fin n) ℝ) (hr : (sum_of_squares_certificate n m t P Q).val d r) :
    ∃ (a : ℕ) (h : Fin a → MvPolynomial (Fin n) ℝ)
      (b : Fin t → ℕ) (s : (j : Fin t) → Fin (b j) → MvPolynomial (Fin n) ℝ)
      (multipliers : Fin m → MvPolynomial (Fin n) ℝ),
      r = (∑ k, h k ^ 2) + (∑ j, (∑ k, s j k ^ 2) * Q j) + ∑ i, multipliers i * P i := by
  obtain ⟨a, h, b, s, mult, hid, -⟩ := ((sum_of_squares_certificate n m t P Q).property d r).mp hr
  exact ⟨a, h, b, s, mult, hid⟩

end MathlibExt.Logic.SumOfSquaresCertificateTest
