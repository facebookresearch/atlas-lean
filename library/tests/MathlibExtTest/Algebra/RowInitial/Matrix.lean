/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.RowInitial.Matrix

open RowInitial MvPolynomial

-- The determinant argument does not require a domain after taking the quotient.
example {m n : ℕ} (L : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) ℚ))
    (I : Ideal (MvPolynomial (Fin m × Fin n) ℚ))
    (h : ∀ i r j k, L i j * L r k - L i k * L r j ∈ I)
    (S : Finset (Fin m)) [Nonempty S] (x y : S → S → Fin n → ℚ)
    (he : ∀ i, ∑ j, x i j = ∑ j, y i j) :
    (Matrix.of fun j i : S => form L j (x i j - y i j)).det ∈ I := by
  exact det_mem h (fun i j => x i j - y i j)
    (fun i => by rw [Finset.sum_sub_distrib, he i, sub_self])
