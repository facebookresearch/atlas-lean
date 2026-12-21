/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

/-!
# Time maps of a compact invariant region

A compact set trapping the trajectories of a continuously differentiable autonomous
vector field for as long as they exist traps them for all forward (or backward) time,
and the time maps are continuous self-maps of the set.
-/

@[expose] public section

open Set
open scoped Manifold

namespace WantedExt.Analysis.CompactInvariantRegionTimeMapsWanted

/-- **Time maps of a compact invariant region.** Let $f$ be a $C^1$ autonomous vector
field on a boundaryless Hausdorff $C^1$ manifold $M$ modelled on a real Banach space,
with maximal flow
$\Phi$, and let $C \subset M$ be compact. Fix $\sigma \in \{-1, 1\}$
and suppose that, for each $p \in C$, the trajectory $t \mapsto \Phi(\sigma t, p)$ stays
in $C$ for $t \ge 0$ for as long as it exists. Then that trajectory exists for every
$t \ge 0$, and for each such $t$ the time map $p \mapsto \Phi(\sigma t, p)$ is a
continuous self-map of $C$. The condition $\sigma\in\{-1,1\}$ is the source's setting; the
specification does not use it.

Sources: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS
Graduate Studies in Mathematics 140, author's preliminary version, §6.3, Lemma 6.3 and the
compact invariant set observation following (6.17), p. 193; §6.2, Theorem 6.1, pp. 189–190
(https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=204), stated there for a
$C^1$ vector field on an open subset of $\mathbb R^n$; the manifold form is this formalization's. -/
theorem_wanted compact_invariant_region_time_maps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M]
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (σ : ℝ) (_hσ : σ = 1 ∨ σ = -1)
    (C : Set M) (hC : IsCompact C)
    (hinv : ∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → (σ * t, p) ∈ maximalMFlowDomain v →
      maximalMFlow v (σ * t, p) ∈ C) :
    (∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → (σ * t, p) ∈ maximalMFlowDomain v) ∧
    ∀ t : ℝ, 0 ≤ t → MapsTo (fun p ↦ maximalMFlow v (σ * t, p)) C C ∧
      ContinuousOn (fun p ↦ maximalMFlow v (σ * t, p)) C

end WantedExt.Analysis.CompactInvariantRegionTimeMapsWanted
