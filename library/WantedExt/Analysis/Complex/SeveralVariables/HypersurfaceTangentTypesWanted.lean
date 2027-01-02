/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature

/-!
# Tangent types of real hypersurfaces under holomorphic maps

Scalar extension puts the complex factor first in `ℂ ⊗[ℝ] E`. In particular, `1 ⊗ₜ[ℝ] (I • v)`
and `I ⊗ₜ[ℝ] v` need not agree: the former uses the complex structure of the ambient space.
-/

open scoped ContDiff TensorProduct Topology

namespace Complex

/-- **Holomorphic maps preserve hypersurface tangent types.** Let $M \subseteq U \subseteq
\mathbb C^n$ and $M' \subseteq \mathbb C^m$ be real hypersurfaces with smooth local defining
functions, where $U$ is open. Suppose $f$ is holomorphic on $U$ and maps $M$ into $M'$.
At each $p \in M$ the complexification of the real differential of $f$ sends each tangent type
of $M$ into the corresponding type of $M'$ at $f(p)$.

The real tangent space is spanned by velocities of curves in the hypersurface. Intersect its
complexification with the complex span of $(\partial_{x_j} - a\partial_{y_j})/2$ for all $j$,
where $a=i$ gives type $(1,0)$ and $a=-i$ gives type $(0,1)$.

If $m=n$ and $f$ has a holomorphic inverse on its open image, then $f(M)$ is a smooth real
hypersurface. At every $p \in M$ the complexified differential is invertible and restricts to
complex-linear isomorphisms onto the respective tangent types of $f(M)$ at $f(p)$.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.3, pp. 62–64 and
Proposition 2.3.2, p. 65)][lebl2026scv] (not read; unverified). -/
theorem_wanted mapsTo_hypersurface_tangent_types {n m : ℕ}
    {U M : Set (EuclideanSpace ℂ (Fin n))} {M' : Set (EuclideanSpace ℂ (Fin m))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    (hU : IsOpen U) (hM : M ⊆ U) (hf : DifferentiableOn ℂ f U) (hmap : Set.MapsTo f M M') :
    let smoothHypersurface {d : ℕ} (S : Set (EuclideanSpace ℂ (Fin d))) :=
      ∀ x ∈ S, ∃ ρ, EuclideanGeometry.IsLocalDefiningFunction S ρ x ∧
        ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ρ y
    let T {d : ℕ} (S : Set (EuclideanSpace ℂ (Fin d))) (x : EuclideanSpace ℂ (Fin d)) (a : ℂ) :=
      let tangent := Submodule.span ℝ {v | ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
        γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ S}
      tangent.baseChange ℂ ⊓ Submodule.span ℂ (Set.range fun j : Fin d =>
        (1 / 2 : ℂ) ⊗ₜ[ℝ] EuclideanSpace.single j (1 : ℂ) - (a / 2) ⊗ₜ[ℝ] EuclideanSpace.single j I)
    let D := fun p => (fderiv ℝ f p).toLinearMap.baseChange ℂ
    smoothHypersurface M → smoothHypersurface M' →
      (∀ p ∈ M, ∀ a ∈ ({I, -I} : Set ℂ), Set.MapsTo (D p) (T M p a) (T M' (f p) a)) ∧
      (m = n → IsOpen (f '' U) → (∃ g, Set.InvOn g f U (f '' U) ∧ DifferentiableOn ℂ g (f '' U)) →
        smoothHypersurface (f '' M) ∧ ∀ p ∈ M, Function.Bijective (D p) ∧
          ∀ a ∈ ({I, -I} : Set ℂ), Set.BijOn (D p) (T M p a) (T (f '' M) (f p) a))

end Complex
