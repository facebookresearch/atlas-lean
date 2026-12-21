/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring

public section

namespace HilbertNullstellensatz

open MvPolynomial

/-- **Weak Nullstellensatz.** Over an algebraically closed field $k$, every proper ideal of
$k[X_1, \dots, X_n]$ has a common zero in $k^n$, where $n$ is any natural number.

Source: [J. S. Milne, *Algebraic Geometry* (Theorem 2.11, p. 39)][milne2024algebraicgeometry]
(not read; unverified). -/
theorem exists_common_zero_of_ne_top {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≠ ⊤) :
    ∃ x : Fin n → k, ∀ f ∈ I, eval x f = 0 := by
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  let : Field (MvPolynomial (Fin n) k ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (MvPolynomial (Fin n) k ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing k _
  let φ : (MvPolynomial (Fin n) k ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  let e := φ.comp (Ideal.Quotient.mkₐ k M)
  refine ⟨e ∘ X, fun f hf ↦ ?_⟩
  rw [← aeval_eq_eval, ← aeval_unique e]
  change φ (Ideal.Quotient.mk M f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIM hf), map_zero]

end HilbertNullstellensatz
