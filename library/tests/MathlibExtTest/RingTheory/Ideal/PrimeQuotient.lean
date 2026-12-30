/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Associated
import Mathlib.RingTheory.Int.Basic
import MathlibExt.RingTheory.Ideal.PrimeQuotient

-- The sign of the first generator does not matter. Reversing the colon would give (3).
example : (Ideal.span {(-12 : ℤ)}).colon (Ideal.span {18} : Ideal ℤ) = Ideal.span {2} := by
  let p : Fin 2 → ℤ := ![2, 3]
  have hp : ∀ i, Prime (p i) := by decide
  have hd : Pairwise fun i j => ¬ Associated (p i) (p j) := by
    simp only [Pairwise, ← Int.natAbs_eq_iff_associated]
    decide
  have h := PrimeQuotient.quotient p hp hd ![2, 1] ![1, 2] (-12) 18 (by decide) (by decide)
    (by rw [← Int.natAbs_eq_iff_associated, Fin.prod_univ_two]; decide)
    (by rw [← Int.natAbs_eq_iff_associated, Fin.prod_univ_two]; decide)
  rw [h.2.1, Fin.prod_univ_two]
  rfl

-- Unit generators admit the empty list of primes.
example : (Ideal.span {(-1 : ℤ)}).colon (Ideal.span {1} : Ideal ℤ) = ⊤ := by
  have h := PrimeQuotient.quotient (fun _ : Fin 0 => (1 : ℤ)) (fun i => Fin.elim0 i)
    (fun {i} => Fin.elim0 i) 0 0 (-1) 1 (by decide) (by decide)
    (by rw [Fin.prod_univ_zero, ← Int.natAbs_eq_iff_associated]; decide)
    (by rw [Fin.prod_univ_zero, ← Int.natAbs_eq_iff_associated])
  rw [h.2.1, h.2.2 rfl, Ideal.span_singleton_one]
