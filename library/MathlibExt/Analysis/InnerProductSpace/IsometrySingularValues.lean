/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Isometries and singular values

The finite list to test for a linear isometry has one singular value per dimension of the
domain. In particular, zeros within that list count; zeros appended after the list do not.
-/

@[expose] public section

namespace LinearMap

open Module InnerProductSpace

/-- **Detecting an isometry by its singular values.** Let $T:E\to F$ be a linear map of
finite-dimensional real or complex inner product spaces, and let $n=\dim E$. In order of
decreasing size, let $s_0,\ldots,s_{n-1}$ be the nonnegative square roots of the eigenvalues of
$T^*T$, counted with multiplicity. Then $T$ preserves distances if and only if $s_i=1$ for
every $0\le i<n$. If $n=0$, this condition is empty.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7E, 7.69, p. 272
(https://linear.axler.net/LADR4e.pdf), for nonzero domain and codomain (chapter assumptions,
p. 227). The cases allowing either space to be zero are derived here. -/
theorem isometry_iff_singularValues_fin_eq_one {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (T : E →ₗ[𝕜] F) :
    Isometry T ↔ ∀ i : Fin (finrank 𝕜 E), T.singularValues i = 1 := by
  let _ := FiniteDimensional.completeSpace 𝕜 E
  let _ := FiniteDimensional.completeSpace 𝕜 F
  have gram : Isometry T ↔ T.adjoint ∘ₗ T = LinearMap.id := by
    change Isometry T.toContinuousLinearMap ↔ _
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    constructor <;> intro h <;> ext x <;> exact DFunLike.congr_fun h x
  rw [gram]
  let hA := T.isSymmetric_adjoint_comp_self
  let b := hA.eigenvectorBasis rfl
  constructor
  · intro h i
    have hv : (hA.eigenvalues rfl i : 𝕜) • b i = (1 : 𝕜) • b i :=
      (hA.apply_eigenvectorBasis rfl i).symm.trans <|
        (DFunLike.congr_fun h (b i)).trans (one_smul 𝕜 (b i)).symm
    have hs := smul_left_injective 𝕜 (b.orthonormal.ne_zero i) hv
    have hr : hA.eigenvalues rfl i = 1 := by exact_mod_cast hs
    rw [T.singularValues_fin rfl i, hr, Real.sqrt_one]
  · intro h
    apply b.toBasis.ext
    intro i
    have hr : hA.eigenvalues rfl i = 1 := by rw [← T.sq_singularValues_fin rfl i, h i, one_pow]
    rw [b.coe_toBasis, LinearMap.id_apply]
    simpa only [hr, RCLike.ofReal_one, one_smul] using hA.apply_eigenvectorBasis rfl i

end LinearMap
