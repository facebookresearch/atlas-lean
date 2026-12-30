/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.Complex.ComplexHessian
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import MathlibExt.Geometry.Manifold.SmoothBoundary

/-! # The Levi form of an oriented boundary: construction wanted -/

open scoped ComplexConjugate InnerProductSpace Manifold

namespace MathlibExt.SeveralComplexVariables

/-- **Levi form on the complex tangent of an oriented boundary.** Let $U$ be open in
$\mathbb C^n$ with smooth boundary, and let $p\in\partial U$. On an open neighbourhood $V$
of $p$, let $r$ be a smooth real function with $r(p)=0$, $dr(p)\ne 0$ and
$U\cap V=\{z\in V:r(z)<0\}$. These hypotheses specify the side of the boundary
(locally $r=0$) for the construction from $r$ and $p$; there is no boundary point when
$n=0$. The complex tangent space $T$ consists of the vectors $v$
with $\sum_j r_{z_j}(p)v_j=0$, where $r_{z_j}$ is the conjugate of $r_{\bar z_j}$.
The Levi form is represented in the induced standard Hermitian inner product on $T$ by a
self-adjoint operator $A:T\to T$ with quadratic values

$$
\langle v,Av\rangle=\sum_{j,k}\overline{v_j}\,r_{\bar z_j z_k}(p)\,v_k.
$$

Levi pseudoconvexity at $p$ means nonnegativity on $T$; strong pseudoconvexity means
strict positivity on every nonzero vector of $T$. The inertia counts the positive,
negative and zero eigenvalues of $A$, in that order, each weighted by its complex
eigenspace dimension. Signs of the quadratic values and eigenvalues are taken on their
real parts. If $T=0$, both conditions hold and all three counts vanish.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, December 9, 2026,
§2.3, pp. 63–64, type $(1,0)$ tangency; Definition 2.3.5, p. 66; discussion of inertia
before Proposition 2.3.6, p. 68)][lebl2026scv] (not read; unverified). -/
public def_wanted orientedBoundaryLeviForm {n : ℕ} {U V : Set (EuclideanSpace ℂ (Fin n))}
    (p : EuclideanSpace ℂ (Fin n)) (r : EuclideanSpace ℂ (Fin n) → ℝ)
    (_hU : Manifold.HasSmoothBoundary 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) U)
    (_hp : p ∈ frontier U)
    (_hr : Manifold.IsLocalDefiningFunction 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) U p V r) :
    Σ T : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Σ A : Module.End ℂ T,
      {data : Prop × Prop × ℕ × ℕ × ℕ //
        let (weak, strong, inertia) := data
        let count := fun sign : ℝ → Prop =>
          ∑ᶠ μ : {μ : A.Eigenvalues // sign μ.val.re}, Module.finrank ℂ (A.eigenspace μ.val.val)
        (∀ v : EuclideanSpace ℂ (Fin n), v ∈ T ↔
          ∑ j, conj (Complex.barDerivAlong (fun z => (r z : ℂ)) (EuclideanSpace.single j 1) p) *
            v j = 0) ∧
        LinearMap.IsSymmetric (𝕜 := ℂ) (E := T) A ∧
        (∀ v : T, ⟪v, A v⟫_ℂ = ∑ j, ∑ k,
          conj (v.val j) * MetaMathlibExt.complexHessian r p k j * v.val k) ∧
        (weak ↔ ∀ v : T, 0 ≤ (⟪v, A v⟫_ℂ).re) ∧
        (strong ↔ ∀ v : T, v ≠ 0 → 0 < (⟪v, A v⟫_ℂ).re) ∧
        inertia = (count (0 < ·), count (· < 0), count (· = 0))}

end MathlibExt.SeveralComplexVariables
