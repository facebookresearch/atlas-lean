/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import MathlibExt.Geometry.Manifold.Riemannian.Volume

/-!
# The boundary Hardy space of a domain in `ℂⁿ`

For a set `U` of `ℂⁿ`, take the functions that are holomorphic on `U` and continuous on its
closure, and their traces on the boundary `∂U`, as classes in `L²(∂U, σ)` for the surface measure
`σ` of `∂U`. The closure of these classes is the boundary Hardy space `H²(∂U)`, which J. Lebl
introduces for bounded domains with smooth boundary.

## Main declarations

* `MetaMathlibExt.boundaryHardySpace U`: the closure in `L²(∂U, σ)` of the classes of the
  boundary traces of the functions holomorphic on `U` and continuous on its closure.

## Implementation notes

* `ℂⁿ` is `EuclideanSpace ℂ (Fin n)`, with its Euclidean metric.
* The surface measure `σ` of `∂U` is the normalized `(2n - 1)`-dimensional Hausdorff measure of
  `ℂⁿ` (`Manifold.normalizedHausdorffMeasure (2 * n - 1)`), restricted to `frontier U`. The
  dimension is natural-number subtraction: for `n = 0` it is `0`, and the boundary of every subset
  of the one-point space `ℂ⁰` is empty.
* A function is holomorphic on `U` when it is complex differentiable on `U` (`DifferentiableOn ℂ`).
* A class of `L²(∂U, σ)` is the trace of `f` when it agrees with `f` `σ`-almost everywhere, that is,
  almost everywhere on `∂U`; the values of `f` off `∂U` play no role. The definition is made for
  every set `U`; it needs none of the source's hypotheses on `U` (bounded, connected, open with
  smooth boundary).
* The inner product of `L²(∂U, σ)` in Mathlib, `⟪f, g⟫ = ∫ ζ, g ζ * conj (f ζ) ∂σ`
  (`MeasureTheory.L2.inner_def`, `RCLike.inner_apply`), is conjugate-linear in its first argument.
  The source's inner product `∫ f ζ * conj (g ζ) ∂σ` of `f` and `g` is Mathlib's `⟪g, f⟫`.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§5.3, p. 165)][lebl2026scv]
-/

@[expose] public section

open MeasureTheory

namespace MetaMathlibExt

/-- **The boundary Hardy space $H^2(\partial U)$.** Let $n$ be a natural number and let
$U \subseteq \mathbb{C}^n$, where $\mathbb{C}^n$ carries its Euclidean metric. Write $\partial U$
for the boundary of $U$ and $\overline{U}$ for its closure, and let $\sigma$ be the surface measure
of $\partial U$: the normalized $(2n - 1)$-dimensional Hausdorff measure of $\mathbb{C}^n$,
restricted to $\partial U$. Take the classes of $L^2(\partial U, \sigma)$, that is, of
square-integrable complex functions modulo equality $\sigma$-almost everywhere, that agree
$\sigma$-almost everywhere with the trace $f|_{\partial U}$ of a function $f$ that is holomorphic
(complex differentiable) on $U$ and continuous on $\overline{U}$. The boundary Hardy space
$H^2(\partial U)$ is the closure of the set of these classes in $L^2(\partial U, \sigma)$.

Its inner product is the one of $L^2(\partial U, \sigma)$. Mathlib's inner product
$\int_{\partial U} \overline{f(\zeta)}\, g(\zeta)\, d\sigma(\zeta)$ of $f$ and $g$ is
conjugate-linear in its first argument, so the inner product
$\langle f, g \rangle = \int_{\partial U} f(\zeta)\, \overline{g(\zeta)}\, d\sigma(\zeta)$ of the
source is Mathlib's inner product of $g$ and $f$.

Source: introduced here, for the Hardy space $H^2(\partial U)$ of
[J. Lebl, *Tasty Bits of Several Complex Variables* (§5.3, p. 165)][lebl2026scv], which is defined
there for a bounded domain (a connected open set, p. 6) $U \subset \mathbb{C}^n$ with smooth
boundary (§2.2, pp. 54–55), with holomorphic functions as in Definition 1.1.2 (p. 14) and
$d\sigma$ the surface measure on $\partial U$. -/
noncomputable def boundaryHardySpace {n : ℕ} (U : Set (EuclideanSpace ℂ (Fin n))) :
    Submodule ℂ (Lp ℂ 2 ((Manifold.normalizedHausdorffMeasure (2 * n - 1)
      (EuclideanSpace ℂ (Fin n))).restrict (frontier U))) :=
  Submodule.topologicalClosure
    { carrier := {g | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ f U ∧
        ContinuousOn f (closure U) ∧ g =ᵐ[_] f}
      zero_mem' := ⟨0, differentiableOn_const 0, continuousOn_const, Lp.coeFn_zero ..⟩
      add_mem' := by
        rintro g₁ g₂ ⟨f₁, hd₁, hc₁, he₁⟩ ⟨f₂, hd₂, hc₂, he₂⟩
        exact ⟨f₁ + f₂, hd₁.add hd₂, hc₁.add hc₂, (Lp.coeFn_add g₁ g₂).trans (he₁.add he₂)⟩
      smul_mem' := by
        rintro c g ⟨f, hd, hc, he⟩
        exact ⟨c • f, hd.const_smul c, hc.const_smul c,
          (Lp.coeFn_smul c g).trans (he.const_smul c)⟩ }

end MetaMathlibExt
