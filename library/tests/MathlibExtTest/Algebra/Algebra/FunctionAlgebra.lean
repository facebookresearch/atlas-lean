/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Algebra.FunctionAlgebra
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic

/-!
# Tests for function algebras

The real polynomial functions with no constant term, the constant functions and the empty family
are function algebras; for a nonempty family over a commutative semiring, being a function algebra
is being the carrier of a non-unital subalgebra, while the empty family is the carrier of none.
-/

open Set

-- The real polynomial functions with no constant term form a function algebra over `ℝ`.
example : IsFunctionAlgebra
    {f : ℝ → ℝ | ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ f = fun x => p.eval x} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨p + q, by simp [hp, hq], by ext x; simp⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨p * q, by rw [Polynomial.mul_coeff_zero, hp, zero_mul], by ext x; simp⟩
  · rintro c _ ⟨p, hp, rfl⟩
    exact ⟨Polynomial.C c * p, by rw [Polynomial.coeff_C_mul, hp, mul_zero], by ext x; simp⟩

-- The constant functions form a function algebra.
example {X K : Type*} [Add K] [Mul K] : IsFunctionAlgebra (range fun c : K => fun _ : X => c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, rfl⟩
  · rintro c _ ⟨a, rfl⟩
    exact ⟨c * a, rfl⟩

-- The empty family is a function algebra.
example {X K : Type*} [Add K] [Mul K] : IsFunctionAlgebra (∅ : Set (X → K)) := by
  simp [IsFunctionAlgebra]

-- The empty family is the carrier of no non-unital subalgebra, since every one contains `0`.
example {X K : Type*} [CommSemiring K] (S : NonUnitalSubalgebra K (X → K)) :
    (S : Set (X → K)) ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨0, zero_mem S⟩

-- Over a commutative semiring, a nonempty family is a function algebra exactly when it is the
-- carrier of a non-unital subalgebra: the scalar multiple of a member by `0` puts `0` in it.
example {X K : Type*} [CommSemiring K] (A : Set (X → K)) (hne : A.Nonempty) :
    IsFunctionAlgebra A ↔ ∃ S : NonUnitalSubalgebra K (X → K), (S : Set (X → K)) = A := by
  constructor
  · rintro ⟨hadd, hmul, hsmul⟩
    obtain ⟨f, hf⟩ := hne
    have h0 : (0 : X → K) ∈ A := by
      have h : (0 : K) • f = 0 := by
        ext x
        simp
      exact h ▸ hsmul 0 f hf
    exact ⟨{ carrier := A
             add_mem' := fun {f g} hf hg => hadd f hf g hg
             zero_mem' := h0
             mul_mem' := fun {f g} hf hg => hmul f hf g hg
             smul_mem' := fun c {f} hf => hsmul c f hf }, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨fun f hf g hg => add_mem hf hg, fun f hf g hg => mul_mem hf hg,
      fun c f hf => SMulMemClass.smul_mem c hf⟩
