/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Commutators with a normal operator

Let `A` be a normal square matrix over `ℝ` or `ℂ` (it commutes with its conjugate transpose), or a
normal linear endomorphism of a finite-dimensional inner product space. If `A` commutes with the
commutator `A * X - X * A`, then `A` commutes with `X`. In terms of `ad A = (X ↦ A * X - X * A)`:
`ad A` and `(ad A) ^ 2` have the same kernel. This applies in particular to self-adjoint and to
skew-adjoint `A`.

The proof uses the trace pairing `(X, Y) ↦ trace (Xᴴ * Y)`, which is positive definite and for which
`ad Aᴴ` is the adjoint of `ad A`. If `A` is normal, `ad A` and `ad Aᴴ` commute. If `ad A` kills
`c = ad A X`, then `ad Aᴴ c` pairs to `0` with itself, so `ad Aᴴ c = 0`, and then `c` pairs to `0`
with itself, so `c = 0`.

## Main results

* `Matrix.commute_of_commute_mul_sub_mul`: the statement for normal matrices.
* `LinearMap.commute_of_commute_mul_sub_mul`: the statement for normal linear endomorphisms of a
  finite-dimensional inner product space.
* `LinearMap.mem_skewAdjoint_iff_inner_map_eq_neg`,
  `LinearMap.commute_of_commute_mul_sub_mul_of_inner_map_eq_neg`: the skew-adjoint case, stated
  with `⟪a x, y⟫ = -⟪x, a y⟫`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer (an algebraic lemma in the proof of Mostow rigidity).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- For the trace pairing `(X, Y) ↦ trace (Xᴴ * Y)`, the adjoint of `X ↦ A * X - X * A` is
`Y ↦ Aᴴ * Y - Y * Aᴴ`. -/
theorem trace_conjTranspose_mul_sub_mul_mul (A X Y : Matrix n n 𝕜) :
    trace ((A * X - X * A)ᴴ * Y) = trace (Xᴴ * (Aᴴ * Y - Y * Aᴴ)) := by
  simp only [conjTranspose_sub, conjTranspose_mul, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  rw [trace_mul_comm Aᴴ (Xᴴ * Y), Matrix.mul_assoc]

/-- If `A` is a normal matrix over `ℝ` or `ℂ` that commutes with `A * X - X * A`, then `A` commutes
with `X`. -/
theorem commute_of_commute_mul_sub_mul {A X : Matrix n n 𝕜} [hA : IsStarNormal A]
    (h : Commute A (A * X - X * A)) : Commute A X := by
  have hAA : A * Aᴴ = Aᴴ * A := by
    rw [← star_eq_conjTranspose]
    exact hA.star_comm_self.symm.eq
  set c := A * X - X * A with hc_def
  clear_value c
  have hc : A * c = c * A := h.eq
  have e1 : A * (Aᴴ * c) = Aᴴ * (c * A) := by rw [← Matrix.mul_assoc, hAA, Matrix.mul_assoc, hc]
  have e2 : A * (c * Aᴴ) = c * (Aᴴ * A) := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hAA]
  have hd : Aᴴ * c - c * Aᴴ = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, trace_conjTranspose_mul_sub_mul_mul,
      conjTranspose_conjTranspose]
    have : A * (Aᴴ * c - c * Aᴴ) - (Aᴴ * c - c * Aᴴ) * A = 0 := by
      rw [mul_sub, sub_mul, e1, e2]
      noncomm_ring
    rw [this, Matrix.mul_zero, trace_zero]
  have hzero : c = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]
    nth_rw 1 [hc_def]
    rw [trace_conjTranspose_mul_sub_mul_mul, hd, Matrix.mul_zero, trace_zero]
  rw [hc_def] at hzero
  exact sub_eq_zero.1 hzero

end Matrix

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- If `a` is a normal linear endomorphism of a finite-dimensional inner product space (it commutes
with its adjoint) that commutes with `a * x - x * a`, then `a` commutes with `x`. -/
theorem commute_of_commute_mul_sub_mul {a x : E →ₗ[𝕜] E} [ha : IsStarNormal a]
    (h : Commute a (a * x - x * a)) : Commute a x := by
  set φ := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis 𝕜 E)
  have : IsStarNormal (φ a) := ⟨by simpa only [map_star] using ha.star_comm_self.map φ⟩
  have hφ : Commute (φ a) (φ a * φ x - φ x * φ a) := by
    simpa only [map_sub, map_mul] using h.map φ
  simpa using (Matrix.commute_of_commute_mul_sub_mul hφ).map φ.symm

/-- A linear endomorphism `a` is skew-adjoint (`star a = -a`, i.e. `adjoint a = -a`) if and only if
`⟪a x, y⟫ = -⟪x, a y⟫` for all `x, y`. -/
theorem mem_skewAdjoint_iff_inner_map_eq_neg {a : E →ₗ[𝕜] E} :
    a ∈ skewAdjoint (E →ₗ[𝕜] E) ↔ ∀ x y, ⟪a x, y⟫_𝕜 = -⟪x, a y⟫_𝕜 := by
  rw [skewAdjoint.mem_iff, star_eq_adjoint, eq_comm, eq_adjoint_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [LinearMap.neg_apply, inner_neg_left, neg_eq_iff_eq_neg]

/-- If `a` is skew-adjoint (`⟪a x, y⟫ = -⟪x, a y⟫` for all `x, y`) on a
finite-dimensional inner product space and commutes with `a * x - x * a`, then `a` commutes with
`x`. -/
theorem commute_of_commute_mul_sub_mul_of_inner_map_eq_neg {a x : E →ₗ[𝕜] E}
    (ha : ∀ x y, ⟪a x, y⟫_𝕜 = -⟪x, a y⟫_𝕜) (h : Commute a (a * x - x * a)) : Commute a x := by
  have : IsStarNormal a :=
    skewAdjoint.isStarNormal_of_mem (mem_skewAdjoint_iff_inner_map_eq_neg.2 ha)
  exact commute_of_commute_mul_sub_mul h

end LinearMap
