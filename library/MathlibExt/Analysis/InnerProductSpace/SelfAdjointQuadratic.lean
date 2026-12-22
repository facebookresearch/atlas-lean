/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Invertible quadratic polynomials in a self-adjoint operator

A monic real quadratic with negative discriminant has no real root. Applied to a self-adjoint
operator in finite dimension, it is invertible because it acts by a nonzero scalar on each
member of an eigenbasis.
-/

@[expose] public section

namespace LinearMap

open Module

/-- **A quadratic with negative discriminant is invertible on a self-adjoint operator.** Let
$T$ be a self-adjoint endomorphism of a finite-dimensional real or complex inner product space.
For real numbers $b,c$ satisfying $b^2<4c$, the operator $T^2+bT+cI$ is invertible, where $I$
is the identity on the space. In the complex case the coefficients act by their real embeddings.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7B, 7.26, p. 243
(https://linear.axler.net/LADR4e.pdf), for a nonzero space (chapter assumptions, p. 227).
The zero-space case is derived here. -/
theorem IsSymmetric.isUnit_quadratic_of_discrim_neg {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {T : End 𝕜 E} (hT : T.IsSymmetric) {b c : ℝ} (h : b ^ 2 < 4 * c) :
    IsUnit (T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (1 : End 𝕜 E)) := by
  let e := hT.eigenvectorBasis rfl
  let P := T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (1 : End 𝕜 E)
  apply (isUnit_iff_range_eq_top P).mpr
  rw [eq_top_iff, ← e.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let t := hT.eigenvalues rfl i
  have hp : 0 < t ^ 2 + b * t + c := by nlinarith [sq_nonneg (2 * t + b)]
  have hq : (t : 𝕜) ^ 2 + (b : 𝕜) * (t : 𝕜) + (c : 𝕜) ≠ 0 := by exact_mod_cast hp.ne'
  rw [e.coe_toBasis]
  apply (P.range.smul_mem_iff hq).mp
  refine ⟨e i, ?_⟩
  change T (T (e i)) + (b : 𝕜) • T (e i) + (c : 𝕜) • e i = _
  have he := show T (e i) = (t : 𝕜) • e i from hT.apply_eigenvectorBasis rfl i
  rw [he, map_smul, he]
  simp only [pow_two, smul_smul, add_smul]

end LinearMap
