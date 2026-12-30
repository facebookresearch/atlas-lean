/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import MathlibExt.Analysis.Distribution.Scaling

/-!
# Linear substitution of a scalar distribution

For an invertible linear map `A` of `ℝ^d` and a scalar distribution `u`, a complex-linear
continuous functional on the complex test functions, the linear substitution `u(A·)` pairs with a
test function `φ` as `|det A|⁻¹ ⟨u, x ↦ φ(A⁻¹ x)⟩`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Distribution.LinearSubstitution

open TopologicalSpace
open scoped Distributions

/-- **Linear substitution of a scalar distribution.** Let $d \in \mathbb{N}$ and let
$\mathcal D(\mathbb R^d) = C_c^\infty(\mathbb R^d; \mathbb C)$ be the complex test functions on
$\mathbb R^d$ (`𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)`), with their canonical topology. A
scalar distribution $u$ is a complex-linear continuous functional on them
(`𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ] ℂ`). For an invertible real linear map $A$
of $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`, the map of an
invertible real $d \times d$ matrix), the linear substitution $u(A\cdot)$ is the scalar
distribution

$$
\langle u(A\cdot), \varphi\rangle = |\det A|^{-1} \langle u, x \mapsto \varphi(A^{-1}x)\rangle,
$$

where $\det A$ is the determinant of $A$ (`LinearMap.det`). The test function
$x \mapsto |\det A|^{-1} \varphi(A^{-1}x)$ is main's scalar-normalized affine pullback
`TestFunction.affineScaleCLM` with scale $|\det A|^{-1}$, linear part $A^{-1}$ and offset $0$, a
continuous real-linear map that is also complex-linear, so $u(A\cdot)$ is again complex-linear
and continuous. The repository page cited below takes $d \ge 1$; the definition does not need
this, so it allows every $d$.

Source: as defined on the repository page `graph/roadmap/Analysis/distributions/`
`test-function-pullbacks/changes-of-coordinates-for-scalar-distributions/`
`linear-substitution-of-a-scalar-distribution.md`, which credits [Victor Ivrii, *Partial
Differential Equations* (§11.1.2, Definition 11.1.3, printed p. 331, and §11.1.3,
Definition 11.1.7, (11.1.8), printed p. 333)][ivrii2021pde] (not read; unverified). -/
noncomputable def linearSubstitution {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ] ℂ) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) →L[ℂ] ℂ :=
  u ∘L
    { toFun := fun φ => TestFunction.affineScaleCLM
        |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹
        A.symm 0 φ
      map_add' := fun φ ψ => map_add _ φ ψ
      map_smul' := fun c φ => TestFunction.ext fun x => by
        simp only [TestFunction.affineScaleCLM_apply, RingHom.id_apply]
        exact smul_comm _ c _
      cont := (TestFunction.affineScaleCLM _ A.symm 0).continuous }

end MathlibExt.Analysis.Distribution.LinearSubstitution
