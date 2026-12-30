/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Central.SkolemNoetherEmbedding
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Tests for the Skolem–Noether theorem for embeddings
-/

namespace MathlibExtTest.Algebra.Central.SkolemNoetherEmbedding

open MathlibExt.Algebra.Central.SkolemNoetherEmbedding

-- With `B = A` and `f` the identity: every automorphism of a central simple algebra is inner.
example {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] (σ : A ≃ₐ[K] A) :
    ∃ u : Aˣ, ∀ a : A, σ a = u * a * ↑u⁻¹ :=
  exists_unit_conj (AlgHom.id K A) σ.toAlgHom

-- Two embeddings of a field extension into a matrix algebra are conjugate by an invertible matrix.
example {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]
    (f g : L →ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ u : (Matrix (Fin n) (Fin n) K)ˣ, ∀ x : L,
      g x = (u : Matrix _ _ _) * f x * (↑u⁻¹ : Matrix _ _ _) :=
  exists_unit_conj f g

-- The source must be simple: `(a, b) ↦ diag (a, a, b)` and `(a, b) ↦ diag (a, b, b)` are maps from
-- `ℚ × ℚ` to `M₃(ℚ)` whose traces differ, so no unit conjugates one to the other.
example : ∃ f g : ℚ × ℚ →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ,
    ¬∃ u : (Matrix (Fin 3) (Fin 3) ℚ)ˣ, ∀ b,
      g b = (u : Matrix _ _ _) * f b * (↑u⁻¹ : Matrix _ _ _) := by
  let p : ℚ × ℚ →ₐ[ℚ] ℚ := AlgHom.fst ℚ ℚ ℚ
  let q : ℚ × ℚ →ₐ[ℚ] ℚ := AlgHom.snd ℚ ℚ ℚ
  let d : (Fin 3 → ℚ) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonalAlgHom ℚ
  refine ⟨d.comp (AlgHom.pi ![p, p, q]), d.comp (AlgHom.pi ![p, q, q]), ?_⟩
  rintro ⟨u, hu⟩
  have h := congrArg Matrix.trace (hu (1, 0))
  rw [Matrix.trace_units_conj] at h
  simp [d, p, q, Fin.sum_univ_three] at h

end MathlibExtTest.Algebra.Central.SkolemNoetherEmbedding
