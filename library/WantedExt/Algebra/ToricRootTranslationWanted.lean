/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
import MathlibExt.Combinatorics.HPolyhedronRecessionCone
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Translation criterion for a toric root

We use dual bases for a finite-rank lattice and its dual. The cone, its supporting
functionals and its dual are over $\mathbb Q$; only the no-line condition uses the
real cone on the same generators.
-/

namespace WantedExt.Algebra.ToricRootTranslationWanted

open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates (Lattice latticeCast)
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (fgCone IsPointed)

/-- **Primitive generator of an extremal ray.** For a cone $\sigma$ in $\mathbb Q^n$,
there is a rational linear functional nonnegative on $\sigma$ whose zero set cuts out
a face of dimension one in $\sigma$. The lattice points of that face are precisely
the nonnegative integer multiples of $u\in\mathbb Z^n$. -/
@[expose] public def IsPrimitiveRayGenerator {n : ℕ} (σ : PointedCone ℚ (Fin n → ℚ))
    (u : Lattice n) : Prop :=
  ∃ ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ, (∀ v ∈ σ, 0 ≤ ℓ v) ∧
    let ρ := {v ∈ σ | ℓ v = 0}
    Module.finrank ℚ (Submodule.span ℚ ρ) = 1 ∧
      ∀ v : Lattice n, (fun i ↦ (v i : ℚ)) ∈ ρ ↔ ∃ k : ℕ, k • u = v

/-- **Translation criterion for a toric root.** Let $N=\mathbb Z^n$ and identify its
integral dual $M$ with $\mathbb Z^n$ by the dot product. For a finite set $G\subseteq N$,
let $\sigma$ be its cone of nonnegative rational combinations. Assume the real cone on
$G$ contains no line. Fix a primitive generator $u$ of an extremal ray of $\sigma$:
its nonnegative integer multiples are all the lattice points on a one-dimensional face
cut out by a rational linear functional nonnegative on $\sigma$.

Let $S$ be the elements of $M$ nonnegative on $\sigma$ and $F=\{m\in S:m\cdot u=0\}$.
For $e\in M$, Liendo's criterion says that $e\cdot u=-1$ and $e\cdot u'\ge 0$ for every
other primitive ray generator $u'$ if and only if $e\notin S$ and $m+e\in S$ for every
$m\in S\setminus F$.

Source: Alvaro Liendo, "Affine $\mathbb T$-varieties of complexity one and locally nilpotent
derivations", Transformation Groups 15 (2010), 389–425, doi:10.1007/s00031-010-9089-2,
arXiv:0812.0802v2, Definition 2.3 and Lemma 2.4, pp. 9–10 (not read; unverified). -/
theorem_wanted toricRootTranslationCriterion {n : ℕ} (G : Finset (Lattice n))
    (_hG : IsPointed (fgCone (G.image (latticeCast n)))) (u e : Lattice n) :
    let toQ : Lattice n → Fin n → ℚ := fun v i ↦ (v i : ℚ)
    let σ := PointedCone.hull ℚ (toQ '' (G : Set _))
    let S := {m : Lattice n | toQ m ∈ PointedCone.dual (dotProductBilin ℚ ℚ) (σ : Set _)}
    let F := {m ∈ S | m ⬝ᵥ u = 0}
    IsPrimitiveRayGenerator σ u →
      ((e ⬝ᵥ u = -1 ∧ ∀ u' : Lattice n, IsPrimitiveRayGenerator σ u' → u' ≠ u → 0 ≤ e ⬝ᵥ u') ↔
        e ∉ S ∧ ∀ m ∈ S \ F, m + e ∈ S)

end WantedExt.Algebra.ToricRootTranslationWanted
